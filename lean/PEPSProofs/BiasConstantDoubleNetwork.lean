import PEPSProofs.BiasConstantReplicaIntegral

/-! Squaring the signed two-copy sum of `bias:eq:markedidentity` gives
the four-replica network. Neither connectivity test is dropped. -/

open SimpleGraph QICLean.ComplexGaussian
open scoped ComplexConjugate

noncomputable section

namespace PEPSProofs.BiasConstant

abbrev PairBit := Fin 2 × Fin 2
abbrev SingleConfig (V : Type*) := (V → Fin 2) × (Sym2 V → PairBit)
abbrev DoubleConfig (V : Type*) := SingleConfig V × SingleConfig V

variable {V : Type*}

def joinLayers (a b : DoubleConfig V) : ReplicaConfig V :=
  (fun v ↦ ![a.1.1 v, a.2.1 v, b.1.1 v, b.2.1 v],
    fun e ↦ (![ (a.1.2 e).1, (a.2.2 e).1, (b.1.2 e).1, (b.2.2 e).1],
      ![(a.1.2 e).2, (a.2.2 e).2, (b.1.2 e).2, (b.2.2 e).2]))

def getCopy (z : ReplicaConfig V) (j : Fin 4) : SingleConfig V :=
  (fun v ↦ z.1 v j, fun e ↦ ((z.2 e).1 j, (z.2 e).2 j))

theorem join_getCopy (z : ReplicaConfig V) :
    joinLayers (getCopy z 0, getCopy z 1) (getCopy z 2, getCopy z 3) = z := by
  apply Prod.ext
  · funext v j
    fin_cases j <;> rfl
  · funext e
    apply Prod.ext <;> funext j <;> fin_cases j <;> rfl

def layerEquiv (V : Type*) : DoubleConfig V × DoubleConfig V ≃ ReplicaConfig V where
  toFun z := joinLayers z.1 z.2
  invFun z := ((getCopy z 0, getCopy z 1), (getCopy z 2, getCopy z 3))
  left_inv _ := rfl
  right_inv := join_getCopy

variable [Fintype V]

def doubleMarks (a : DoubleConfig V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e ↦ a.1.2 e ≠ 0 ∨ a.2.2 e ≠ 0

theorem doubleMarks_fst (a b : DoubleConfig V) :
    layer (joinLayers a b) {0,1} = doubleMarks a := by
  ext e
  simp [layer, doubleMarks, joinLayers, Prod.ext_iff]
  tauto

theorem doubleMarks_snd (a b : DoubleConfig V) :
    layer (joinLayers a b) {2,3} = doubleMarks b := by
  ext e
  simp [layer, doubleMarks, joinLayers, Prod.ext_iff]
  tauto

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def doubleConfigs : Finset (DoubleConfig V) :=
  Finset.univ.filter fun a ↦ doubleMarks a ∈ spanningSets G

theorem joinLayers_mem (a b : DoubleConfig V) :
    joinLayers a b ∈ replicaConfigs G ↔ a ∈ doubleConfigs G ∧ b ∈ doubleConfigs G := by
  simp [replicaConfigs, doubleConfigs, doubleMarks_fst, doubleMarks_snd]

variable {G} (P : Ports G) (H : Finset V) (r : ℂ)

def copyIndex (a : SingleConfig V) (v : V) (f : PairBit → Fin 2) : ReplicaIndex :=
  (a.1 v, f (a.2 (P.edge v 0)), f (a.2 (P.edge v 1)),
    f (a.2 (P.edge v 2)), f (a.2 (P.edge v 3)))

def copyAmp (i : ReplicaIndex) (x : Sample ReplicaIndex) : ℂ :=
  r * coordinate i x + if i = 0 then 1 else 0

def copyGram (a : SingleConfig V) (v : V) (x : Sample ReplicaIndex) : ℂ :=
  copyAmp r (copyIndex P a v Prod.fst) x * conj (copyAmp r (copyIndex P a v Prod.snd) x)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem replicaGram_join (a b : DoubleConfig V) (v : V) (x : Sample ReplicaIndex)
    (U : Finset (Fin 4)) :
    replicaGram r U (P.indices (joinLayers a b) v Prod.fst)
        (P.indices (joinLayers a b) v Prod.snd) x =
      copyGram P (if 0 ∈ U then r else 0) a.1 v x *
      copyGram P (if 1 ∈ U then r else 0) a.2 v x *
      copyGram P (if 2 ∈ U then r else 0) b.1 v x *
      copyGram P (if 3 ∈ U then r else 0) b.2 v x := by
  rw [replicaGram, Fin.prod_univ_four]
  rfl

def doubleGram (a : DoubleConfig V) (v : V) (x : Sample ReplicaIndex) : ℂ :=
  if v ∈ H then copyGram P r a.1 v x * copyGram P 0 a.2 v x -
    copyGram P 0 a.1 v x * copyGram P r a.2 v x
  else copyGram P r a.1 v x * copyGram P r a.2 v x

omit [Fintype V] [DecidableRel G.Adj] in
theorem localGram_join (a b : DoubleConfig V) (v : V) (x : Sample ReplicaIndex) :
    localGram P H r (joinLayers a b) v x =
      doubleGram P H r a v x * doubleGram P H r b v x := by
  by_cases h : v ∈ H <;> simp [localGram, doubleGram, h, holeGram, replicaGram_join] <;> ring

/-- The two-copy sum on the support, including the two signed holes. -/
def doubleNetwork (x : V → Sample ReplicaIndex) : ℂ :=
  ∑ a ∈ doubleConfigs G, ∏ v, doubleGram P H r a v (x v)

theorem doubleNetwork_sq (x : V → Sample ReplicaIndex) :
    doubleNetwork P H r x ^ 2 = replicaNetwork P H r x := by
  rw [doubleNetwork, sq, Finset.sum_mul_sum, ← Finset.sum_product', replicaNetwork]
  refine Finset.sum_equiv (layerEquiv V) ?_ ?_
  · rintro ⟨a, b⟩
    exact Finset.mem_product.trans (joinLayers_mem G a b).symm
  · rintro ⟨a, b⟩ _
    change _ = fixedConfig P H r (joinLayers a b) x
    simp only [fixedConfig, localGram_join, Finset.prod_mul_distrib]

end PEPSProofs.BiasConstant
