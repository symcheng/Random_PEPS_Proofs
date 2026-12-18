import PEPSProofs.CheckerboardSevenSpliceDrop
import PEPSProofs.CheckerboardSevenSpliceCollect

/-! Index the joining and closed labels as one output register before reading a block. -/

open Matrix MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped ComplexOrder ENNReal Matrix
open TNLean.PEPS

noncomputable section

namespace PEPSProofs.ReadoutBorn.SevenBoundary

variable {V : Type*} [Fintype V] [LinearOrder V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : ℕ} {v : V} {R S T : Finset V}
  {K B J : Type*} [Fintype K] [Fintype B] [Fintype J]

def spread (R S : Finset V) (L : K → B → Rim G R → Fin D)
    (t : SeamLabels G R S D × K) (b : B) := plug t.1 (L t.2 b)

theorem spread_norm (R S : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (ψ : Input B J) (z : gaussianGraphSamples G D 2) :
    ‖launch R S L s w U ψ z‖ ^ 2 =
      energy (net R (spread R S L) s w U z) ψ := by
  rw [launch, emission_norm, energy_eq, energy_eq]
  simp only [Fintype.sum_prod_type]
  rfl

theorem spread_cost (R S : Finset V) (L : K → B → Rim G R → Fin D)
    (s : ℂ) (w : V → Fin 2 → ℝ) (U : Finset V) (r : ℝ) (ψ : Input B J) :
    blockCost R S L s w U r ψ =
      moment (gaussianGraphLaw G D 2) (net R (spread R S L) s w U) r ψ := by
  exact lintegral_congr fun z ↦ congrArg (readoutInverseEnergy r) (spread_norm R S L s w U ψ z)

def Distinct (L : K → B → Rim G R → Fin D) : Prop :=
  Function.Injective (fun t : K × B ↦ L t.1 t.2)

omit [Fintype V] in
theorem plug_again (μ ν : SeamLabels G R S D) (θ : Rim G R → Fin D) :
    plug μ (plug ν θ) = plug μ θ := by
  funext f
  unfold plug
  split <;> simp_all

omit [Fintype V] [Fintype K] [Fintype B] in
theorem spread_distinct [NeZero D] (hd : Disjoint R S)
    {L : K → B → Rim G R → Fin D} (hL : Distinct L)
    (hz : ∀ k b, plug (R := R) (S := S) (fun _ ↦ 0) (L k b) = L k b) :
    Distinct (spread R S L) := by
  rintro ⟨⟨μ,k⟩,b⟩ ⟨⟨ν,m⟩,c⟩ h
  change plug μ (L k b) = plug ν (L m c) at h
  have hh := congrArg (plug (R := R) (S := S) (fun _ ↦ (0 : Fin D))) h
  rw [plug_again, plug_again, hz, hz] at hh
  have hp : (k,b) = (m,c) := hL hh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
  have he : μ = ν := by
    funext e
    have he' := congrFun h ⟨e.val,(regionJoiningEdge_boundary R S hd e).1⟩
    exact (dite_eq_left e.property).symm.trans (he'.trans (dite_eq_left e.property))
  rw [he]

theorem spread_card (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (hr : Disjoint R T) (hs : Disjoint S T) (hd : Disjoint R S) :
    Fintype.card (SeamLabels G R S D × Records G D R T) =
      D ^ (bonds G R (S ∪ T)).card := by
  have h := Fintype.card_congr (gather (G := G) (D := D) hr hs hd)
  simpa only [Records, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin] using h

theorem start_distinct [NeZero D] (hr : Disjoint R T) :
    Distinct (start (G := G) (D := D) R T) := by
  rintro ⟨k,⟨⟩⟩ ⟨m,⟨⟩⟩ h
  refine Prod.ext (funext fun e ↦ ?_) rfl
  have hh := congrFun h ⟨e.val,bonds_rim hr e.property⟩
  change start R T k () _ = start R T m () _ at hh
  rw [start, start, dite_eq_left e.property, dite_eq_left e.property] at hh
  exact hh

end PEPSProofs.ReadoutBorn.SevenBoundary
