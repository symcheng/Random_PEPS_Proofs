import PEPSProofs.GraphGaussian
import PEPSProofs.TorusArithmeticCost
import QICLean.Algebra.TupleEquiv
import TNLean.PEPS.TorusGraphBondContraction

/-! Exact norm contraction on the torus with labelled horizontal and vertical bonds,
including self-bonds at period one and parallel bonds at period two. -/

namespace PEPSProofs

open TNLean.PEPS (TorusVertex torusBondNetwork torusBondNetwork_one)
open MeasureTheory ProbabilityTheory QICLean.ComplexGaussian
open scoped BigOperators ComplexConjugate

/-- The four legs are ordered top, right, bottom and left as in TNLean. -/
abbrev TorusLegs (K : Type*) := K × K × K × K

abbrev NativeTorusRows (L D p : ℕ) :=
  TorusVertex L L → Fin p → TorusLegs (Fin D) → ℂ

private def mapTorusLegs {K J : Type*} (f : K → J) (v : TorusLegs K) : TorusLegs J :=
  (f v.1, f v.2.1, f v.2.2.1, f v.2.2.2)

variable {L D p : ℕ} [NeZero L]

/-- Squared norm in the physical product basis of the labelled-bond PEPS. -/
noncomputable def nativeTorusSquaredNorm (A : NativeTorusRows L D p) : ℝ :=
  ∑ σ : TorusVertex L L → Fin p,
    Complex.normSq (torusBondNetwork (fun v => A v (σ v)) 1 1)

/-- The unnormalized local double layer pairs ket and bra on each labelled bond. -/
noncomputable def nativeTorusGram (A : NativeTorusRows L D p)
    (v : TorusVertex L L) (q : TorusLegs (Fin D × Fin D)) : ℂ :=
  ∑ s, A v s (mapTorusLegs Prod.fst q) * star (A v s (mapTorusLegs Prod.snd q))

private abbrev TorusBonds (K : Type*) :=
  (TorusVertex L L → K) × (TorusVertex L L → K)

private def bondLegs {K : Type*} (b : TorusBonds (L := L) K)
    (v : TorusVertex L L) : TorusLegs K :=
  (b.2 v, b.1 v, b.2 (v.1, v.2 - 1), b.1 (v.1 - 1, v.2))

private def zipTorusBonds :
    (TorusBonds (L := L) (Fin D) × TorusBonds (L := L) (Fin D)) ≃
      TorusBonds (L := L) (Fin D × Fin D) where
  toFun q := (fun v => (q.1.1 v, q.2.1 v), fun v => (q.1.2 v, q.2.2 v))
  invFun q := ((fun v => (q.1 v).1, fun v => (q.2 v).1),
    (fun v => (q.1 v).2, fun v => (q.2 v).2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- The native norm is exactly the unnormalized double-layer contraction.
The two bond families keep their labels when a lattice period is one or two. -/
theorem nativeTorusSquaredNorm_eq_gram (A : NativeTorusRows L D p) :
    (nativeTorusSquaredNorm A : ℂ) = torusBondNetwork (nativeTorusGram A) 1 1 := by
  unfold nativeTorusSquaredNorm
  simp_rw [torusBondNetwork_one, ← Fintype.sum_prod_type']
  have h := finite_double_layer_summation
    (fun _ : TorusVertex L L => (Finset.univ : Finset (Fin p)))
    (fun v s (b : TorusBonds (L := L) (Fin D)) => A v s (bondLegs b v))
  simp only [Fintype.piFinset_univ, bondLegs] at h
  rw [h, ← Fintype.sum_prod_type', ← (zipTorusBonds (L := L) (D := D)).sum_comp]
  rfl

open TorusArithmetic (scalarOp dot run_dot storeMatrix run_storeMatrix periodicContraction
  run_periodicContraction)
open TNLean.MPS.AreaLaw.RationalContractionCost (Arithmetic run_vectorOfFnM run_bind run_pure)

private noncomputable def gramEntry (a b : Fin p → ℂ) : Arithmetic ℂ := do
  let conjugates ← Vector.ofFnM fun s => scalarOp (fun z _ => star z) (b s) 0
  dot a fun s => conjugates[s.val]

private theorem run_gramEntry (a b : Fin p → ℂ) :
    (gramEntry a b).run = (∑ s, a s * star (b s), Multiplicative.ofAdd (3 * p)) := by
  have h := run_vectorOfFnM
    (fun s => scalarOp (fun z _ => star z) (b s) 0)
    (fun s => star (b s)) (D := p) (c := 1) (fun _ => rfl)
  rw [gramEntry, run_bind, h]
  simp only [Vector.getElem_ofFn, run_dot]
  congr 1
  change p * 1 + 2 * p = 3 * p
  omega

private noncomputable def nativeTorusGramTable (A : NativeTorusRows L D p) :
    Arithmetic (TorusVertex L L → TorusLegs (Fin D × Fin D) → ℂ) := do
  let site := (Fintype.equivFin (TorusVertex L L)).symm
  let legs := (Fintype.equivFin (TorusLegs (Fin D))).symm
  let tables ← Vector.ofFnM fun v =>
    storeMatrix fun a b => gramEntry (fun s => A (site v) s (legs a))
      (fun s => A (site v) s (legs b))
  pure fun v q =>
    tables[(site.symm v).val] (legs.symm (mapTorusLegs Prod.fst q))
      (legs.symm (mapTorusLegs Prod.snd q))

private theorem run_nativeTorusGramTable (A : NativeTorusRows L D p) :
    (nativeTorusGramTable A).run =
      (nativeTorusGram A, Multiplicative.ofAdd ((L * L) * D ^ 8 * (3 * p))) := by
  classical
  let site := (Fintype.equivFin (TorusVertex L L)).symm
  let legs := (Fintype.equivFin (TorusLegs (Fin D))).symm
  let entry v a b := ∑ s, A (site v) s (legs a) * star (A (site v) s (legs b))
  have h v := run_storeMatrix _ (Matrix.of (entry v))
    (fun a b => run_gramEntry (fun s => A (site v) s (legs a))
      (fun s => A (site v) s (legs b)))
  have htab := run_vectorOfFnM _ _ h
  unfold nativeTorusGramTable
  rw [run_bind, htab, run_pure]
  congr 1
  · funext v q
    simp [nativeTorusGram, entry, site, legs]
  · simp [TorusVertex, Fintype.card_prod, Fintype.card_fin]
    ring

/-- Count and evaluate the unnormalized Gram table, then contract its periodic rows. -/
noncomputable def nativeTorusNorm (A : NativeTorusRows L D p) : Arithmetic ℂ := do
  let gram ← nativeTorusGramTable A
  periodicContraction gram

/-- Exact squared norm and operation count for any positive period. -/
theorem run_nativeTorusNorm (A : NativeTorusRows L D p) :
    (nativeTorusNorm A).run =
      ((nativeTorusSquaredNorm A : ℂ), Multiplicative.ofAdd
        ((L * L) * D ^ 8 * (3 * p) + L * (L + 3) * ((D * D) ^ L) ^ 3 + (D * D) ^ L)) := by
  rw [nativeTorusNorm, run_bind, run_nativeTorusGramTable, run_periodicContraction,
    nativeTorusSquaredNorm_eq_gram]
  simp [TorusSlice, Fintype.card_prod, mul_assoc]

/-- The exact fallback has a uniform bound in terms of the two local dimensions. -/
theorem run_nativeTorusNorm_small (A : NativeTorusRows L D p) (hL : L ≤ 2) :
    (nativeTorusNorm A).run.1 = (nativeTorusSquaredNorm A : ℂ) ∧
      (nativeTorusNorm A).run.2.toAdd ≤ 4 * D ^ 8 * (3 * p) +
        10 * ((D * D) ^ 2) ^ 3 + (D * D) ^ 2 := by
  rw [run_nativeTorusNorm]
  refine ⟨rfl, ?_⟩
  have hpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have h : L = 1 ∨ L = 2 := by omega
  have hd : (D * D) ^ L ≤ (D * D) ^ 2 := by
    rcases eq_or_ne D 0 with rfl | hD
    · simp [zero_pow (Nat.ne_of_gt hpos)]
    · exact Nat.pow_le_pow_right (by positivity) hL
  have hcard : L * L ≤ 4 := by rcases h with rfl | rfl <;> decide
  have hrow : L * (L + 3) ≤ 10 := by rcases h with rfl | rfl <;> decide
  exact add_le_add
    (add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard))
      (Nat.mul_le_mul hrow (Nat.pow_le_pow_left hd 3))) hd

/-- The independent Gaussian coordinates of the labelled native virtual legs. -/
abbrev nativeTorusSamples (L D p : ℕ) :=
  TorusVertex L L → Sample (Fin p × TorusLegs (Fin D))

noncomputable def nativeTorusLaw (L D p : ℕ) [NeZero L] :
    Measure (nativeTorusSamples L D p) :=
  Measure.pi fun _ => law (Fin p × TorusLegs (Fin D))

instance : IsProbabilityMeasure (nativeTorusLaw L D p) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : TorusVertex L L =>
    law (Fin p × TorusLegs (Fin D))))

noncomputable def nativeTorusGaussianRows (x : nativeTorusSamples L D p) :
    NativeTorusRows L D p :=
  fun v s i => coordinate (s, i) (x v)

section DistinctBonds

open TNLean.PEPS (torusGraph torusIncidentLegEquiv torusIncidentFamily graphBondNetwork
  graphBondNetwork_torusIncidentFamily)

variable [Fact (1 < L)] [Fact (2 < L)]

/-- Identify the graph half-edge assignments with the four native virtual coordinates. -/
noncomputable def nativeTorusSiteIndexEquiv (v : TorusVertex L L) :
    SiteIndex (torusGraph L L) D v ≃ TorusLegs (Fin D) :=
  ((torusIncidentLegEquiv v).symm.arrowCongr (Equiv.refl (Fin D))).trans
    (finFourArrowEquiv (Fin D))

/-- Coordinate change for a torus with four distinct incident bonds at every site. -/
noncomputable def nativeRowsToSquare :
    NativeTorusRows L D p ≃ SiteRows (torusGraph L L) D p :=
  Equiv.piCongrRight fun v => Equiv.piCongrRight fun _ : Fin p =>
    (nativeTorusSiteIndexEquiv v).symm.arrowCongr (Equiv.refl ℂ)

@[simp] theorem nativeRowsToSquare_apply (A : NativeTorusRows L D p) (v : TorusVertex L L)
    (s : Fin p) (i : SiteIndex (torusGraph L L) D v) :
    nativeRowsToSquare A v s i = A v s (nativeTorusSiteIndexEquiv v i) := rfl

/-- The manuscript's graph norm agrees with the native torus norm when all bonds
are distinct. This identifies the exact and approximate branches' inputs. -/
theorem graphSquaredNorm_nativeRowsToSquare (A : NativeTorusRows L D p) :
    graphSquaredNorm (nativeRowsToSquare A) = nativeTorusSquaredNorm A := by
  unfold graphSquaredNorm nativeTorusSquaredNorm
  refine Finset.sum_congr rfl fun σ _ => congrArg Complex.normSq ?_
  let site (v : TorusVertex L L) (q : Fin 4 → Fin D) (s : Fin p) :=
    A v s (finFourArrowEquiv _ q)
  have h := graphBondNetwork_torusIncidentFamily site σ
  change graphBondNetwork (torusIncidentFamily site) σ = _
  rw [h]
  rfl

private noncomputable def nativeSampleSiteIndex (v : TorusVertex L L) :
    (Fin p × TorusLegs (Fin D)) ≃ (Fin p × Fin (Fintype.card (SiteIndex (torusGraph L L) D v))) :=
  Equiv.prodCongr (Equiv.refl _) ((nativeTorusSiteIndexEquiv v).symm.trans (Fintype.equivFin _))

private noncomputable def nativeSampleSiteIsometry (v : TorusVertex L L) :
    Sample (Fin p × TorusLegs (Fin D)) ≃ₗᵢ[ℝ] gaussianGraphSiteSample (torusGraph L L) D p v :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.prodCongr (nativeSampleSiteIndex v) (Equiv.refl (Fin 2)))

/-- Reindex just the virtual coordinates, leaving the physical and real/imaginary
coordinates fixed. -/
noncomputable def nativeSamplesToGraph :
    nativeTorusSamples L D p ≃ gaussianGraphSamples (torusGraph L L) D p :=
  Equiv.piCongrRight fun v => (nativeSampleSiteIsometry v).toEquiv

theorem nativeSamplesToGraph_measurePreserving :
    MeasurePreserving (nativeSamplesToGraph (L := L) (D := D) (p := p)) (nativeTorusLaw L D p)
      (gaussianGraphLaw (torusGraph L L) D p) :=
  measurePreserving_pi _ _ fun v =>
    ⟨(nativeSampleSiteIsometry v).continuous.measurable, stdGaussian_map (nativeSampleSiteIsometry v)⟩

/-- Transport event probabilities between the native and graph coordinates. -/
theorem nativeSamplesToGraph_real_preimage
    (s : Set (gaussianGraphSamples (torusGraph L L) D p)) :
    (nativeTorusLaw L D p).real (nativeSamplesToGraph ⁻¹' s) =
      (gaussianGraphLaw (torusGraph L L) D p).real s := by
  let e := MeasurableEquiv.piCongrRight fun v : TorusVertex L L =>
    (nativeSampleSiteIsometry (D := D) (p := p) v).toMeasurableEquiv
  exact congrArg ENNReal.toReal
    ((nativeSamplesToGraph_measurePreserving (L := L) (D := D) (p := p)).measure_preimage_emb
      e.measurableEmbedding s)

theorem gaussianGraphRows_nativeSamplesToGraph (x : nativeTorusSamples L D p) :
    gaussianGraphRows (nativeSamplesToGraph x) = nativeRowsToSquare (nativeTorusGaussianRows x) := by
  funext v s i
  simp [gaussianGraphRows, nativeTorusGaussianRows, coordinate_apply, nativeSamplesToGraph,
    nativeSampleSiteIsometry, nativeSampleSiteIndex, LinearIsometryEquiv.piLpCongrLeft_apply]

end DistinctBonds

end PEPSProofs
