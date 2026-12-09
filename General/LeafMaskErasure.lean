module

/- SPDX-License-Identifier: MIT -/
public import General.LeftEndpointErasure

@[expose] public section

namespace General.LeafMaskErasure

open PairSeat
open Projection EndpointLabels EndpointErasure WeightedErasure MaskSchedule LeftEndpointErasure

variable {m : Nat} {ell : Fin m → Nat}

theorem atEndpoints_of_leaves {mask : VertexSet ell} (h : LeavesOnly mask) :
    AtEndpoints mask :=
  ⟨h.1,fun i k hk => .inr (h.2 i k hk)⟩

theorem leaves_drop {mask : VertexSet ell} (h : LeavesOnly mask) (y : Vertex ell) :
    LeavesOnly (drop mask y) :=
  ⟨fun ho => h.1 ((has_drop _ _ _).mp ho).2,
    fun i k hk => h.2 i k ((has_drop _ _ _).mp hk).2⟩

theorem leftChoice_none {mask P : VertexSet ell} (h : LeavesOnly mask) :
    leftChoice mask P = fun _ => none := by
  funext i
  by_cases hi : 3 ≤ ell i
  · rw [leftChoice, dif_pos hi]
    have hn : ¬ Has mask (firstLabel i hi) := by
      intro hP
      have hh := h.2 i ⟨0, by omega⟩ hP
      change 0 = ell i - 1 at hh
      omega
    simp [choice, bool_false_of_not_has hn]
  · simp [leftChoice,hi]

theorem leaves_ne {i j : Fin m} (h : i ≠ j) (hl : ∀ i, 0 < ell i) :
    leaf i (hl i) ≠ leaf j (hl j) :=
  arm_names_ne h _ _

theorem rightChoice_swap_leaves {mask P : VertexSet ell} (hl : ∀ i, 0 < ell i)
    {i j : Fin m} (hne : i ≠ j) (hMi : Has mask (leaf i (hl i))) (hMj : Has mask (leaf j (hl j))) :
    rightChoice hl mask (swapLabel P (leaf i (hl i)) (leaf j (hl j))) =
      GraphCounts.replaceArm
        (GraphCounts.replaceArm (rightChoice hl mask P) i (some false)) j (some true) := by
  change mask (leaf i (hl i)) = true at hMi
  change mask (leaf j (hl j)) = true at hMj
  funext k
  by_cases hkj : k = j
  · subst k
    simp only [GraphCounts.replaceArm, if_pos rfl, rightChoice, choice, hMj, if_true, swap_here_z]
  · rw [GraphCounts.replaceArm, if_neg hkj]
    by_cases hki : k = i
    · subst k
      simp only [GraphCounts.replaceArm, if_pos rfl, rightChoice, choice, hMi, if_true,
        swap_here_y (leaves_ne hne hl)]
    · rw [GraphCounts.replaceArm, if_neg hki]
      simp only [rightChoice, choice]
      rw [swap_elsewhere (leaves_ne hki hl) (leaves_ne hkj hl)]

theorem finish_leaves {r : Nat} {mask : VertexSet ell} (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InRange ell r) {i : Fin m}
    (hM : LeavesOnly mask) (hZ : Has mask (leaf i (hl i)))
    (weights : ∀ M, LeavesOnly M → Has M (leaf i (hl i)) →
      ∀ j, j ≠ i → Has M (leaf j (hl j)) → ∀ P,
        Has P (leaf j (hl j)) ∧ ¬ Has P (leaf i (hl i)) →
        0 < completionWeight (objectList ell r) (project M (fun _ => true)) P →
        completionWeight (objectList ell r) (project M (fun _ => true)) P ≤
          completionWeight (objectList ell r) (project M (fun _ => true))
            (swapLabel P (leaf j (hl j)) (leaf i (hl i)))) :
    ∃ T, (∀ v, Has T v ↔ v = leaf i (hl i)) ∧
      CompletionDominates (objectList ell r) Has
        (project mask (fun _ => true)) (project T (fun _ => true)) := by
  classical
  let z := leaf i (hl i)
  let good := fun M : VertexSet ell => LeavesOnly M ∧ Has M z
  let done := fun M : VertexSet ell => ∀ v, Has M v → v = z
  have step (M) (hg : good M) (hd : ¬ done M) :
      ∃ y, Has M y ∧ good (drop M y) ∧
        CompletionDominates (objectList ell r) Has
          (project M (fun _ => true)) (project (drop M y) (fun _ => true)) := by
    have hex : ∃ v, Has M v ∧ v ≠ z := by
      apply Classical.byContradiction
      intro h
      exact hd (fun v hv => Classical.byContradiction fun hne => h ⟨v,hv,hne⟩)
    obtain ⟨v,hv,hne⟩ := hex
    cases v with
    | centre => exact False.elim (hg.1.1 hv)
    | arm j k =>
      have hk := hg.1.2 j k hv
      have he : Vertex.arm j k = leaf j (hl j) := congrArg (Vertex.arm j) (Fin.ext hk)
      rw [he] at hv hne
      let y := leaf j (hl j)
      have hdj : j ≠ i := fun e => by subst j; exact hne rfl
      have hy : y ≠ .centre := by
        change Vertex.arm j _ ≠ .centre
        intro e
        cases e
      refine ⟨y,hv,⟨leaves_drop hg.1 y,(has_drop _ _ _).mpr ⟨hne.symm,hg.2⟩⟩,?_⟩
      exact erase_endpoint hm hl hr (atEndpoints_of_leaves hg.1) hy hne
        (weights M hg.1 hg.2 j hdj hv)
  obtain ⟨T,ht,hd,hstep⟩ := finish_mask r good done step mask ⟨hM,hZ⟩
  exact ⟨T,fun v => ⟨hd v, fun e => e.symm ▸ ht.2⟩,hstep⟩

end General.LeafMaskErasure
