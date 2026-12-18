import PEPSProofs.BiasConstantFrontCorner
import PEPSProofs.BiasConstantFrontRecursion

/-! A frontier potential for the weighted count of connected supports. -/

open SimpleGraph PEPSProofs.ReadoutBorn

noncomputable section

namespace PEPSProofs.BiasConstant.Front

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The candidate factors count sites, extra contacts with P, internal
bonds, contacts with R, and multiple contacts with still unseen sites. -/
def price (P R F U : Finset V) : ℝ :=
  f ^ F.card * t ^ (links G F P - F.card) * r ^ innerEdges G F *
  s ^ links G F R * u ^ overlap G F U

theorem price_nonneg (P R F U : Finset V) : 0 ≤ price G P R F U := by
  unfold price f t r s u
  positivity

theorem contacts_pos {P R : Finset V} {y : V} (hy : y ∈ front G P R) :
    1 ≤ deg G P y := by
  obtain ⟨_,_,p,hp,ha⟩ := mem_front.mp hy
  exact Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,hp⟩⟩

theorem card_le_links {P R F : Finset V} (h : F ⊆ front G P R) : F.card ≤ links G F P := by
  simpa only [links, Finset.sum_const, smul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := F) (fun _ hz ↦ contacts_pos G (h hz))

theorem deg_erase (A : Finset V) (y : V) : deg G (A.erase y) y = deg G A y := by
  unfold deg
  congr 1
  ext z
  by_cases hz : z = y
  · subst z
    simp
  · simp [hz]

variable {P R : Finset V} {y : V}

theorem price_pending (hy : y ∈ front G P R) :
    let F := (front G P R).erase y
    let W := opened G P R y
    let U := unseen G P R \ W
    price G P R (front G P R) (unseen G P R) =
      price G P R F U * (f * t ^ (deg G P y - 1) * r ^ deg G F y *
        s ^ deg G R y * u ^ links G W F) := by
  intro F W U
  have he : y ∉ F := Finset.notMem_erase _ _
  have hf : front G P R = insert y F := (Finset.insert_erase hy).symm
  have hdeg := contacts_pos G hy
  have hcnt : F.card ≤ links G F P := card_le_links G (Finset.erase_subset y (front G P R))
  have ht : deg G P y + links G F P - (F.card + 1) =
      links G F P - F.card + (deg G P y - 1) := by omega
  have ho : overlap G (insert y F) (unseen G P R) = links G W F + overlap G F U :=
    overlap_insert G F _ he
  rw [hf, price, price, Finset.card_insert_of_notMem he, links_insert G P he,
    links_insert G R he, innerEdges_insert G he, ht, ho]
  simp only [pow_add, pow_one]
  ring

theorem price_reject (hy : y ∈ front G P R) :
    let F := (front G P R).erase y
    let W := opened G P R y
    let U := unseen G P R \ W
    price G P (insert y R) (front G P (insert y R)) (unseen G P (insert y R)) =
      price G P R F U * (s ^ deg G F y * u ^ (links G W F - (seen G F W).card)) := by
  intro F W U
  have hs : W ⊆ unseen G P R := Finset.inter_subset_right
  have he : links G F (insert y R) = deg G F y + links G F R := by
    rw [links_comm, links_insert G F (mem_front.mp hy).2.1, links_comm G R]
  rw [front_reject, unseen_reject hy]
  change price G P (insert y R) F (unseen G P R) = _
  rw [price, price, he, overlap_split G F hs]
  unfold U
  simp only [pow_add]
  ring

open TNLean.PEPS (TorusVertex torusGraph)

variable {L : ℕ} [NeZero L] [Fact (1 < L)] [Fact (2 < L)]

local notation "TV" => TorusVertex L L
local notation "TG" => torusGraph L L

variable {A B : Finset (TorusVertex L L)} {z : TorusVertex L L}

omit [Fact (2 < L)] in
theorem price_accept (hL : 4 ≤ L) (hz : z ∈ front TG A B) :
    let F := (front TG A B).erase z
    let W := opened TG A B z
    let U := unseen TG A B \ W
    price TG (insert z A) B (front TG (insert z A) B) (unseen TG (insert z A) B) =
      price TG A B F U * (t ^ deg TG F z * f ^ W.card * r ^ links TG W F *
        s ^ links TG W B * u ^ (links TG W U - (fresh TG F W U).card)) := by
  intro F W U
  obtain ⟨_,hzero,hw,hdis⟩ := opened_links hL hz
  have hi : innerEdges TG W = 0 := by
    have he := twice_innerEdges TG W
    change links TG W W = 0 at hzero
    omega
  have ht : links TG (F ∪ W) (insert z A) - (F ∪ W).card =
      links TG F A - F.card + deg TG F z := by
    have hc : F.card ≤ links TG F A := card_le_links TG (Finset.erase_subset z (front TG A B))
    rw [links_union TG _ hdis, links_comm TG F, links_insert TG F (mem_front.mp hz).1,
      links_comm TG A F, hw, Finset.card_union_of_disjoint hdis]
    unfold F W at *
    omega
  rw [front_accept, unseen_accept hz]
  change price TG (insert z A) B (F ∪ W) U = _
  rw [price, price, ht, Finset.card_union_of_disjoint hdis, innerEdges_union TG hdis,
    hi, Nat.add_zero, links_comm TG F W, links_union TG B hdis, overlap_union TG hdis]
  simp only [pow_add]
  ring

theorem branch_cost (h j k l d p q e : ℕ) (hh : 1 ≤ h) (hs : h+j+k+l=4)
    (hd : d ≤ l) (hp : d ≤ p) (hf : forced h l ≤ p+q) (hm : reach h l ≤ p+q+e) :
    s^j * u^(p-d) + a * c^(h-1) * (t^j * f^l * r^p * s^q * u^e) ≤
      f * t^(h-1) * r^j * s^k * u^p := by
  have hu : 0 < u := by norm_num [u]
  have h₀ := mul_le_mul_of_nonneg_right (branch_bound h j k l d p q e hh hs hd hp hf hm)
    (pow_nonneg hu.le (p-d))
  rw [add_mul, div_mul_cancel₀ _ (by positivity), mul_assoc _ (u^d), ← pow_add,
    Nat.add_sub_of_le hp] at h₀
  simpa only [mul_assoc] using h₀

omit [Fact (2 < L)] in
def current (A B : Finset TV) : ℝ := price TG A B (front TG A B) (unseen TG A B)

theorem current_step (hL : 4 ≤ L) (hd : Disjoint A B) (hz : z ∈ front TG A B) :
    current A (insert z B) + a * c ^ (deg TG A z - 1) * current (insert z A) B ≤
      current A B := by
  let F := (front TG A B).erase z
  let W := opened TG A B z
  let U := unseen TG A B \ W
  have hs : deg TG A z + deg TG F z + deg TG B z + W.card = 4 := by
    unfold F
    rw [deg_erase]
    exact (sum_degrees TG hd z).trans (torus_degree_four z)
  have hp : (seen TG F W).card ≤ links TG W F :=
    (seen_le TG F W).trans_eq (links_comm TG F W)
  have h := branch_cost (deg TG A z) (deg TG F z) (deg TG B z) W.card
    (seen TG F W).card (links TG W F) (links TG W B)
    (links TG W U - (fresh TG F W U).card) (contacts_pos TG hz) hs
    (Finset.card_le_card (Finset.filter_subset _ _)) hp (forced_le hz) (reach_le hL hd hz)
  unfold current
  rw [price_reject TG hz, price_accept hL hz, price_pending TG hz]
  have hb := mul_le_mul_of_nonneg_left h (price_nonneg TG A B F U)
  rw [mul_add] at hb
  exact le_trans (le_of_eq (congrArg (_ + ·) (mul_left_comm _ _ _))) hb

end PEPSProofs.BiasConstant.Front
