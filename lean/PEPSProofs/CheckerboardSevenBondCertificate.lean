import PEPSProofs.CheckerboardSevenBondMatrices
import PEPSProofs.CheckerboardSevenBondPrefix

/-! The exact D=7 strip laws and both sparse dual potentials in checkerboard_seven_data.py. -/

noncomputable section

namespace PEPSProofs.ReadoutBorn.CheckerboardSeven

open scoped Classical
set_option maxRecDepth 4096

/-- In base-three order of the six entries. The outer pair selects axis
and the inner pair selects color (black first). Each block has a fixed prefix. -/
abbrev DualEntry := (ℤ × ℤ) × (ℤ × ℤ)

private def nilFee : DualEntry := ((0, 0), (0, 0))

private def driftBlock00 : Array DualEntry := #[
  ((0, -1469966), (0, 1920095)), ((0, 0), (4168153, 0)), ((-923560, -1593418), (0, 2032668)),
  ((-2157874, -2134495), (5677322, 447191)), ((0, -3076890), (0, 0)), nilFee,
  ((0, -1460778), (2323307, 0)), nilFee, ((0, 0), (0, 5100427)), ((0, -1687378), (0, 0)),
  ((0, 258992), (4355745, 1392405)), ((0, 0), (0, 2763613)), ((0, 0), (2951524, 0)),
  ((-968314, 1428893), (0, 780142)), nilFee, ((0, -1836594), (0, 0)), nilFee, nilFee, ((0, 0), (0, 1889021)),
  ((0, 0), (4676469, 1229291)), ((0, -2029381), (0, 0)), ((0, -2307367), (0, 0)), nilFee, nilFee,
  ((-884891, -2113235), (919030, 3489598)), nilFee, ((0, -2684247), (0, 5124101)),
  ((0, 0), (0, 2905449)), ((0, 0), (0, 1001551)), nilFee, ((0, 0), (6752350, 0)), ((-4268803, 0), (0, 0)),
  nilFee, ((0, 0), (0, 4715339)), nilFee, nilFee, ((0, -4061749), (0, 4016085)),
  ((0, 0), (2407201, 1195578)), nilFee,
  ((-2120466, -4956140), (3960016, 0)), ((0, -1569370), (3085553, 691120)), nilFee, nilFee, nilFee, nilFee,
  ((0, 0), (0, 2869234)), ((0, 0), (0, 1001551)), nilFee, nilFee, nilFee, nilFee, ((0, 0), (0, 4785137)),
  nilFee, nilFee,
  ((-3363019, 0), (0, 1573256)), nilFee, ((0, -2414226), (0, 1698767)), ((0, 0), (4958466, 0)), nilFee,
  nilFee,
  ((0, 0), (0, 3008504)), nilFee, ((0, -2596099), (0, 0)), ((0, 0), (0, 1795966)), nilFee, nilFee,
  ((0, 0), (0, -458244)), nilFee, nilFee, nilFee, nilFee, nilFee, ((0, -2119335), (0, 0)), nilFee,
  nilFee, nilFee, nilFee, nilFee,
  ((0, -1358448), (0, 0)), nilFee, ((757347, -2040140), (0, 0))]

private def driftBlock01 : Array DualEntry := #[
  ((0, -1383134), (0, 2630275)), ((0, 0), (2350233, 700863)), ((-1894739, 0), (1516064, -2348766)),
  ((0, -2944237), (0, 0)), ((0, -3673913), (7697231, 1812474)), nilFee, ((0, -1373188), (0, 0)), nilFee,
  nilFee,
  ((0, 0), (3259979, 3144495)), nilFee, nilFee, ((-2036428, -349090), (0, 0)), ((0, 0), (0, 3957999)),
  nilFee, nilFee, nilFee,
  nilFee, ((0, 0), (0, 3359549)), ((0, 0), (2840685, 0)), ((0, 0), (1563775, -2297768)), nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee,
  ((-2307812, 0), (2447535, 2985539)), ((0, 0), (0, 58223)), nilFee, ((-1820793, 0), (0, 0)),
  ((0, 0), (0, 154150)), nilFee, nilFee, nilFee, nilFee, ((-3007647, -6400218), (0, 0)), nilFee, nilFee,
  ((0, -7251105), (0, 5178375)), nilFee, nilFee, nilFee, nilFee, nilFee, ((0, 0), (2399823, 2985539)),
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  ((0, -2584291), (0, 0)), nilFee, ((0, -2619152), (0, 0)), nilFee, nilFee, nilFee,
  ((0, -1040330), (0, 0)), nilFee,
  ((0, -2698233), (0, 0)), nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee]

private def driftBlock02 : Array DualEntry := #[
  ((0, -1028405), (2108329, 744429)), ((0, 99284), (0, 0)), ((0, -1138786), (0, 618909)),
  ((0, -1205084), (0, 0)), ((0, -2071843), (0, 0)), nilFee, ((-1540310, -1018275), (0, 0)), nilFee,
  ((0, -2518108), (0, 1839375)), ((0, 0), (0, 1079926)), ((0, 0), (4020822, 5321905)),
  ((0, 0), (1341622, 1075500)), nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, ((0, -839194), (0, 0)),
  ((0, 0), (3800775, 5171134)), ((0, 0), (1143180, 880352)), nilFee, nilFee, nilFee,
  ((0, -832776), (0, -75472)), nilFee,
  ((0, -1490586), (0, 1669829)),
  nilFee, ((-1783108, 0), (0, 0)), nilFee, ((0, -2190303), (0, 0)), nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  ((0, -1622614), (0, -26892)), ((0, -5637414), (0, 0)), ((0, -1696915), (0, 0)), nilFee, nilFee, nilFee,
  ((-3096120, -164015), (664963, 0)), nilFee, ((0, -1838413), (0, 856853)), ((0, 0), (1029814, 167427)),
  nilFee, ((0, 0), (194028, 193460)), nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  ((-164486, 0), (0, -26818)), nilFee,
  ((0, -633353), (0, -43824)), nilFee, nilFee, nilFee, ((0, -7498), (0, 0)), nilFee, ((692289, 0), (0, 0))]

private def driftBlock10 : Array DualEntry := #[
  ((-1473579, 0), (728324, 3852836)), ((0, -2926977), (0, 3064852)), ((0, -4630353), (0, 4160858)),
  ((0, 0), (4500929, 2362788)), ((-2960835, -5275543), (6604323, 0)), nilFee,
  ((0, 0), (6443845, 4932727)), nilFee, ((0, -6161572), (5321758, 6465824)), ((0, 0), (0, 3924424)),
  ((-755867, 0), (0, 0)), ((0, 0), (2090687, 4056841)), ((-485810, -3727252), (5161914, 0)),
  ((1690371, 0), (6774669, 0)), nilFee, ((-595651, 0), (0, 0)), nilFee, nilFee,
  ((-5128357, -3808076), (0, 0)), nilFee,
  ((-4203730, 0), (0, 0)), nilFee, nilFee, nilFee, nilFee, nilFee, ((0, -4440631), (0, 0)),
  ((-864184, -7095395), (0, 4801609)), ((-2514349, 0), (1003736, 0)), nilFee,
  ((0, -4471320), (5282208, 3827842)), ((-4911492, 0), (0, 2473852)), nilFee,
  ((0, 0), (6539351, 6120977)), nilFee, nilFee, ((0, 0), (0, 5676164)),
  ((0, -5199558), (3352301, 3016374)), nilFee,
  ((0, -8600271), (6289313, 5896375)), ((-2041244, -5393586), (0, 4766703)), nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee,
  ((0, 0), (0, 3427945)), nilFee, nilFee, ((0, 0), (3530963, 0)), nilFee, nilFee, ((0, 0), (0, 4479589)),
  nilFee,
  ((0, 0), (0, 5286949)), ((0, 0), (0, 3579127)), nilFee, ((0, 0), (0, 3606934)),
  ((0, 0), (4448503, 3777494)), nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee]

private def driftBlock11 : Array DualEntry := #[
  ((0, -2307321), (0, 3267558)), ((-2856283, 0), (0, 0)), ((0, -2426708), (-1075471, -2311836)),
  ((0, 0), (1375342, 0)), ((0, 0), (0, 1837533)), nilFee, ((0, -2392653), (0, 0)), nilFee,
  ((24298, 0), (0, 0)), ((0, -2112467), (0, 0)), ((-78902, 419653), (-961620, 0)),
  ((0, 0), (0, -4766793)), ((885465, -45159), (0, 194028)), nilFee, nilFee, ((-7225, -2087243), (0, 0)),
  nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  ((-862614, -5709629), (-115722, 3000794)), ((0, -4184014), (0, 0)), nilFee,
  ((0, 0), (3736018, 2989371)), ((0, -5294055), (0, 126191)), nilFee, nilFee, nilFee, nilFee,
  ((0, -4837432), (-1285623, 604818)), ((0, -2202562), (-1733236, -2429620)), nilFee,
  ((-2333597, -5762960), (3930046, 3173716)), ((-320218, -2396590), (0, 0)), nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee]

private def driftBlock12 : Array DualEntry := #[
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee]

private def driftBlock20 : Array DualEntry := #[
  ((0, -644185), (0, 0)), ((0, 257879), (0, 135822)), ((-1034215, 0), (1722654, 0)),
  ((0, -1157238), (0, -371970)), ((0, 0), (1340840, 27661)), nilFee, ((-1659266, 0), (0, 2447399)), nilFee,
  ((0, 0), (0, 4120976)), nilFee, nilFee, nilFee, ((2569243, -2441694), (0, 0)), ((0, 2247178), (0, 0)),
  nilFee, nilFee, nilFee, nilFee,
  ((0, -1138726), (2970307, 1227455)), nilFee, ((0, 0), (1517541, 1692733)), nilFee, nilFee, nilFee,
  ((0, 0), (0, 2654144)), nilFee, ((0, -1732011), (0, 0)),
  ((0, 0), (1466592, 0)), nilFee, nilFee, ((0, 0), (1030460, 1355575)), nilFee, nilFee,
  ((0, 0), (0, 3763424)), nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, ((0, 0), (2848752, 2876423)),
  ((0, 0), (3957886, 0)), nilFee, nilFee, nilFee, nilFee,
  ((0, 0), (0, 3772402)), nilFee, nilFee,
  ((0, -1429958), (0, 574240)), nilFee, ((0, -1411497), (0, 699237)), ((0, 0), (-740559, 0)), nilFee, nilFee,
  ((0, 160388), (0, 2081578)), nilFee, ((-4234449, -1536406), (0, 0)), nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee,
  ((0, -1236661), (0, 1350924)), nilFee, ((0, -1152311), (0, 0)), nilFee, nilFee, nilFee,
  ((0, -578076), (0, 2243532)),
  nilFee, ((-954506, -1202317), (0, 3046984))]

private def driftBlock21 : Array DualEntry := #[
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee]

private def driftBlock22 : Array DualEntry := #[
  ((0, -58935), (0, 0)), ((-3753173, 954034), (3786139, 0)), ((0, -171635), (1077156, 0)),
  ((-1820142, -385000), (0, 0)), ((0, -1393244), (0, 0)), nilFee, ((-1316294, 0), (2041350, -742055)), nilFee,
  ((-171560, -928797), (0, 898760)), nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, ((0, 2827), (0, 165065)),
  ((0, 0), (0, 4368111)), nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, ((692258, -654866), (0, 0)),
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  nilFee,
  ((-3883308, -1133689), (836367, -884206)), ((0, -4964298), (0, 0)),
  ((-2915163, -1110282), (0, -856853)), nilFee, nilFee, nilFee, ((-3899979, 397588), (0, -741862)), nilFee,
  ((0, -1211676), (0, 0)), nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee, nilFee,
  ((0, 0), (0, -720139)), nilFee, nilFee, nilFee, nilFee, nilFee,
  ((-692258, 654866), (662308, 0)), nilFee, nilFee]

def driftPrices : Fin 9 → Array DualEntry :=
  ![driftBlock00, driftBlock01, driftBlock02, driftBlock10, driftBlock11,
    driftBlock12, driftBlock20, driftBlock21, driftBlock22]

theorem driftPrices_size (i : Fin 9) : (driftPrices i).size = 81 := by
  fin_cases i <;> rfl

def driftIndex (v : Fin 6 → Fin 3) : Fin 9 × Fin 81 :=
  finProdFinEquiv.symm (readoutEightWordCode v)

theorem driftIndex_lt (v : Fin 6 → Fin 3) :
    (driftIndex v).2.val < (driftPrices (driftIndex v).1).size := by
  rw [driftPrices_size]
  exact (driftIndex v).2.isLt

def sevenPotential (vertical : Bool) : PotentialTable := fun c v ↦
  let u := (driftPrices (driftIndex v).1)[(driftIndex v).2.val]'(driftIndex_lt v)
  let t := if vertical then u.2 else u.1
  if c then t.2 else t.1

theorem sevenPotential_free (vertical c : Bool) :
    sevenPotential vertical c (fun _ ↦ 2) = 0 := by
  cases vertical <;> cases c <;> rfl

def SevenWindowChecks : Prop :=
  CodeChecks (sevenPotential false) (sevenPotential true) (exactScores sevenStrips)

theorem seven_window_budget (hw : SevenWindowChecks) :
    WindowChecks (sevenPotential false) (sevenPotential true) (exactScores sevenStrips) := by
  exact windows_of_codes (sevenPotential_free false) (sevenPotential_free true)
    (fun i ↦ stripLog_free (sevenStrips i).kernel) hw

/-- The remaining assumptions are the finite spin, polygon and window
inequalities and the two Gaussian moment bounds along routed cuts. -/
theorem joint_of_certificate {K : ℝ}
    (hs : SpinChecks) (hp : PolygonCounts) (hw : SevenWindowChecks) (hc : RoutedCuts K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) [NeZero n] [Fact (1 < n)] [Fact (2 < n)] (he : 2 ∣ n) (phase : ZMod 2),
        CheckerboardJointGuarantee n 7 2 {v | checkerboardSevenBlack he phase v = true}
          C (1 / 2000) := by
  obtain ⟨H, hH, hf⟩ := seven_strip_checks
  exact joint_of_windows hs (polygonSeries_le_of_orderSixteen_prefix (prefix_of_counts hp))
    hH (seven_window_budget hw) hf hc

end PEPSProofs.ReadoutBorn.CheckerboardSeven
