import PEPSProofs.CheckerboardSevenSpliceJoin
import PEPSProofs.CheckerboardSevenSpliceVector

/-! The product identity for actual weighted graphs and all purified inputs. -/

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder ENNReal Matrix
open PEPSProofs.FrontierFive.Cut QICLean.ComplexGaussian QICLean.HaarProjection
open TNLean.PEPS
open ManyBody (Edge)
open PEPSProofs.GaugeGrouping (finiteGluingBoundary graphOpenRegionNetwork_union_fin)

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {R S T : Finset V}
  {K M B P J Q : Type*}

def merge (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (k : K × M) (b : B × P) := combine (L k.1 b.1) (H k.2 b.2)

def feed (R S : Finset V) (L : K → B → Rim G T → Fin D)
    (k : K) (b : SeamLabels G R S D × B) := plug b.1 (L k b.2)

def joinedRows (hd : Disjoint R S) :
    Output G D R × Output G D S ≃ Output G D (R ∪ S) :=
  Equiv.piFinsetUnion (fun v ↦ Fin 2 ⊕ SiteIndex G D v) hd

def combineRows (hd : Disjoint R S) :
    (K × Output G D R) × (M × Output G D S) ≃ (K × M) × Output G D (R ∪ S) :=
  (Equiv.prodProdProdComm _ _ _ _).trans ((Equiv.refl _).prodCongr (joinedRows hd))

omit [Fintype V] in
theorem rows_left (hd : Disjoint R S) (σ : Output G D R) (τ : Output G D S) :
    (fun v : R ↦ joinedRows hd (σ,τ) ⟨v.val, Finset.mem_union_left _ v.property⟩) = σ := by
  exact funext fun v ↦ Equiv.piFinsetUnion_left _ hd v.property _

omit [Fintype V] in
theorem rows_right (hd : Disjoint R S) (σ : Output G D R) (τ : Output G D S) :
    (fun v : S ↦ joinedRows hd (σ,τ) ⟨v.val, Finset.mem_union_right _ v.property⟩) = τ := by
  exact funext fun v ↦ Equiv.piFinsetUnion_right _ hd v.property _

theorem net_union [NeZero D] (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) (o : K × Output G D R) (n : M × Output G D S) (b : B) (p : P) :
    net (R ∪ S) (merge L H) (s * t) w U z (combineRows hd (o,n)) (b,p) =
      ∑ μ, net R (feed R S L) s w U z o (μ,b) * net S (feed R S H) t w U z n (μ,p) := by
  change net (R ∪ S) (merge L H) (s * t) w U z ((o.1,n.1),joinedRows hd (o.2,n.2)) _ = _
  simp only [net, merge, field_union hd, rows_left hd, rows_right hd, feed, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ mul_mul_mul_comm _ _ _ _

variable [Fintype K] [Fintype M] [Fintype B] [Fintype P] [Fintype J] [Fintype Q]

theorem net_union_energy [NeZero D] (hd : Disjoint R S)
    (L : K → B → Rim G R → Fin D) (H : M → P → Rim G S → Fin D)
    (s t : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V)
    (z : gaussianGraphSamples G D 2) (ψ : Input B J) (φ : Input P Q) :
    energy (net (R ∪ S) (merge L H) (s * t) w U z) (attach φ ψ) =
      energy (net S (feed R S H) t w U z)
        (attach φ (emission (net R (feed R S L) s w U z) ψ)) := by
  exact emission_energy _ _ _ (combineRows hd) (net_union hd L H s t w U z) ψ φ

end PEPSProofs.ReadoutBorn.SevenBoundary
