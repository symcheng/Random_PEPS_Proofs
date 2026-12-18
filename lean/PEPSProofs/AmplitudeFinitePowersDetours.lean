import PEPSProofs.CheckerboardStarTorusGeometry

/-! A local certificate for the four crossing edges forced by one change of spin. -/

noncomputable section



namespace PEPSProofs.AmplitudeFinitePowers

open ReadoutBorn.CheckerboardStar

abbrev Point := ℤ × ℤ

/-- Four undirected-edge-disjoint paths. Shorter rows backtrack on
their own first edge to use the common nine-step index set. -/
def route : Fin 4 → Fin 10 → Point :=
  ![![0,(1,0),0,(1,0),0,(1,0),0,(1,0),0,(1,0)],
    ![0,(0,1),0,(0,1),0,(0,1),0,(0,1),(1,1),(1,0)],
    ![0,(0,-1),0,(0,-1),0,(0,-1),0,(0,-1),(1,-1),(1,0)],
    ![0,(-1,0),(-1,1),(-1,2),(0,2),(1,2),(2,2),(2,1),(2,0),(1,0)]]

theorem route_ends : ∀ i, route i 0 = 0 ∧ route i (Fin.last 9) = starSpoke 0 := by
  decide +kernel

theorem route_box : ∀ i j, inOffsetBox 2 (route i j) := by
  unfold inOffsetBox
  decide +kernel

theorem route_adj : ∀ i (j : Fin 9), coordinateAdjacent (route i j.castSucc) (route i j.succ) := by
  unfold coordinateAdjacent
  decide +kernel

def routeTag (p q : Point) : Fin 4 :=
  if p.1 < 0 ∨ q.1 < 0 ∨ 1 < p.1 ∨ 1 < q.1 ∨ 1 < p.2 ∨ 1 < q.2 then 3
  else if p.2 < 0 ∨ q.2 < 0 then 2
  else if 0 < p.2 ∨ 0 < q.2 then 1
  else 0

theorem route_tag : ∀ i (j : Fin 9),
    routeTag (route i j.castSucc) (route i j.succ) = i ∧
    routeTag (route i j.succ) (route i j.castSucc) = i := by
  decide +kernel

theorem route_change (P : Point → Prop) (h : ¬(P 0 ↔ P (starSpoke 0))) (i : Fin 4) :
    ∃ j : Fin 9, ¬(P (route i j.castSucc) ↔ P (route i j.succ)) := by
  by_contra! hn
  have walk (j : Fin (9 + 1)) : P 0 ↔ P (route i j) := by
    induction j using Fin.induction with
    | zero => rw [(route_ends i).1]
    | succ j ih => exact ih.trans (hn j)
  exact h (by simpa only [(route_ends i).2] using walk (Fin.last 9))

end PEPSProofs.AmplitudeFinitePowers
