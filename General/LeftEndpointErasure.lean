module

/- SPDX-License-Identifier: MIT -/
public import General.EndpointErasure
public import General.MaskSchedule

@[expose] public section

namespace General.LeftEndpointErasure

open PairSeat
open Projection EndpointLabels EndpointErasure WeightedErasure MaskSchedule

variable {m : Nat} {ell : Fin m → Nat}

theorem arm_names_ne {i j : Fin m} (h : i ≠ j) (a : Fin (ell i)) (b : Fin (ell j)) :
    Vertex.arm i a ≠ Vertex.arm j b := by
  intro he
  cases he
  exact h rfl

theorem first_ne_leaf {i : Fin m} (hi : 3 ≤ ell i) (hp : 0 < ell i) :
    firstLabel i hi ≠ leaf i hp := by
  intro he
  have hh := congrArg (fun v : Vertex ell => match v with | .centre => 0 | .arm _ k => k.val) he
  change 0 = ell i - 1 at hh
  omega

theorem bool_eq_of_has {P Q : VertexSet ell} {v : Vertex ell} (h : Has P v ↔ Has Q v) :
    P v = Q v := by
  cases hp : P v <;> cases hq : Q v <;> simp_all [Has]

theorem bool_false_of_not_has {P : VertexSet ell} {v : Vertex ell} (h : ¬ Has P v) :
    P v = false := by cases hp : P v <;> simp_all [Has]

theorem swap_elsewhere {P : VertexSet ell} {y z v : Vertex ell} (hy : v ≠ y) (hz : v ≠ z) :
    swapLabel P y z v = P v := by
  apply bool_eq_of_has
  rw [has_swapLabel]
  exact ⟨fun h => (h.resolve_left hz).2, fun h => .inr ⟨hy,h⟩⟩

theorem swap_here_y {P : VertexSet ell} {y z : Vertex ell} (hd : y ≠ z) :
    swapLabel P y z y = false :=
  bool_false_of_not_has (fun h => ((has_swapLabel _ _ _ _).mp h).elim hd (fun t => t.1 rfl))

theorem swap_here_z {P : VertexSet ell} {y z : Vertex ell} :
    swapLabel P y z z = true := (has_swapLabel _ _ _ _).mpr (.inl rfl)

theorem swap_submask {P mask : VertexSet ell} {y z : Vertex ell}
    (h : Subset P mask) (hz : Has mask z) : Subset (swapLabel P y z) mask := by
  intro v hv
  rcases (has_swapLabel _ _ _ _).mp hv with rfl | ⟨_, hv⟩
  · exact hz
  · exact h v hv

theorem left_options_after_swap {mask P : VertexSet ell} (hl : ∀ i, 0 < ell i)
    (i : Fin m) (hi : 3 ≤ ell i)
    (hM : Has mask (firstLabel i hi)) (hZ : Has mask (leaf i (hl i)))
    (hP : Has P (firstLabel i hi)) (hQ : ¬ Has P (leaf i (hl i))) :
    let T := swapLabel P (firstLabel i hi) (leaf i (hl i))
    leftChoice mask T = GraphCounts.replaceArm (leftChoice mask P) i (rightChoice hl mask P i) ∧
    rightChoice hl mask T = GraphCounts.replaceArm (rightChoice hl mask P) i (leftChoice mask P i) := by
  dsimp only
  change mask (firstLabel i hi) = true at hM
  change mask (leaf i (hl i)) = true at hZ
  change P (firstLabel i hi) = true at hP
  constructor
  · funext j
    by_cases h : j = i
    · subst j
      simp only [GraphCounts.replaceArm, if_pos rfl, leftChoice, dif_pos hi, rightChoice,
        choice, hM, hZ, if_true, swap_here_y (first_ne_leaf hi (hl i)), bool_false_of_not_has hQ]
    · rw [GraphCounts.replaceArm, if_neg h]
      by_cases hj : 3 ≤ ell j
      · simp only [leftChoice, dif_pos hj, choice]
        have ha : firstLabel j hj ≠ firstLabel i hi := arm_names_ne h _ _
        have hb : firstLabel j hj ≠ leaf i (hl i) := arm_names_ne h _ _
        rw [swap_elsewhere ha hb]
      · simp [leftChoice, hj]
  · funext j
    by_cases h : j = i
    · subst j
      simp only [GraphCounts.replaceArm, if_pos rfl, leftChoice, dif_pos hi, rightChoice,
        choice, hM, hZ, if_true, swap_here_z, hP]
    · rw [GraphCounts.replaceArm, if_neg h]
      simp only [rightChoice, choice]
      have ha : leaf j (hl j) ≠ firstLabel i hi := arm_names_ne h _ _
      have hb : leaf j (hl j) ≠ leaf i (hl i) := arm_names_ne h _ _
      rw [swap_elsewhere ha hb]

theorem left_weight_swap {mask : VertexSet ell} (r : Nat) (hl : ∀ i, 0 < ell i)
    (hE : AtEndpoints mask) (i : Fin m) (hi : 3 ≤ ell i)
    (hM : Has mask (firstLabel i hi)) (hZ : Has mask (leaf i (hl i)))
    (P : VertexSet ell) (hP : Has P (firstLabel i hi) ∧ ¬ Has P (leaf i (hl i)))
    (hpos : 0 < completionWeight (objectList ell r) (project mask (fun _ => true)) P) :
    completionWeight (objectList ell r) (project mask (fun _ => true)) P ≤
      completionWeight (objectList ell r) (project mask (fun _ => true))
        (swapLabel P (firstLabel i hi) (leaf i (hl i))) := by
  obtain ⟨A,_,he⟩ := Replacement.completion_exists_of_positive hpos
  have hsub : Subset P mask := he ▸ hits_submask
  rw [completionWeight_eq hl hE hsub, completionWeight_eq hl hE (swap_submask hsub hZ)]
  have heq := left_options_after_swap hl i hi hM hZ hP.1 hP.2
  rw [heq.1,heq.2]
  have hleft : ∀ j, leftChoice mask P j ≠ none → 3 ≤ ell j := fun j => leftChoice_long
  rw [← GraphCounts.fixedFibreCount_swap_endpoints (on := false) hl hleft i hi r,
    ← GraphCounts.fixedFibreCount_swap_endpoints (on := true) hl hleft i hi r]
  exact Nat.le_refl _

def LeavesOnly (mask : VertexSet ell) : Prop :=
  ¬ Has mask .centre ∧ ∀ (i : Fin m) (k : Fin (ell i)),
    Has mask (.arm i k) → k.val = ell i - 1

theorem after_left_erasures {mask : VertexSet ell} {r : Nat} (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InRange ell r) (hE : AtEndpoints mask) (hL : KeepLeaves hl mask) :
    ∃ T, LeavesOnly T ∧ KeepLeaves hl T ∧
      CompletionDominates (objectList ell r) Has
        (project mask (fun _ => true)) (project T (fun _ => true)) := by
  classical
  let good := fun M : VertexSet ell => AtEndpoints M ∧ KeepLeaves hl M
  have step (M) (hgood : good M) (hn : ¬ LeavesOnly M) :
      ∃ y, Has M y ∧ good (drop M y) ∧
        CompletionDominates (objectList ell r) Has
          (project M (fun _ => true)) (project (drop M y) (fun _ => true)) := by
    have hex : ∃ (i : Fin m) (h : 3 ≤ ell i), Has M (firstLabel i h) := by
      apply Classical.byContradiction
      intro hx
      apply hn
      refine ⟨hgood.1.1, ?_⟩
      intro i k hk
      rcases hgood.1.2 i k hk with ⟨h0,hi⟩ | he
      · have he : Vertex.arm i k = firstLabel i hi := congrArg (Vertex.arm i) (Fin.ext h0)
        exact False.elim (hx ⟨i,hi,he ▸ hk⟩)
      · exact he
    obtain ⟨i,hi,hM⟩ := hex
    let y := firstLabel i hi
    have hy : y ≠ .centre := by
      change Vertex.arm i ⟨0, by omega⟩ ≠ .centre
      intro e
      cases e
    have hlne (j : Fin m) : leaf j (hl j) ≠ y := by
      by_cases h : j = i
      · subst j
        exact (first_ne_leaf hi (hl i)).symm
      · exact arm_names_ne h _ _
    have hZ := hgood.2 i
    refine ⟨y,hM,⟨endpoints_drop hgood.1 y,keepLeaves_drop hgood.2 hlne⟩,?_⟩
    exact erase_endpoint hm hl hr hgood.1 hy (hlne i).symm
      (left_weight_swap r hl hgood.1 i hi hM hZ)
  obtain ⟨T,ht,hd,hs⟩ := finish_mask r good LeavesOnly step mask ⟨hE,hL⟩
  exact ⟨T,hd,ht.2,hs⟩

end General.LeftEndpointErasure
