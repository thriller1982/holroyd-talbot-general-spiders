module

/- SPDX-License-Identifier: MIT -/
public import General.InitialGraph
public import General.GlobalErasure
public import General.LeafMaskErasure
public import General.RankOne

@[expose] public section

namespace General.MainAssembly

open PairSeat
open Projection WeightedErasure MaskSchedule GlobalErasure
open InitialCompression LeafMaskErasure LeftEndpointErasure

variable {m : Nat} {ell : Fin m → Nat}

/-- The sole interface to the leaf comparison, expressed in the exact
    graph rank universe and actual final masks. -/
def LeafSwapBound (ell : Fin m → Nat) (hl : ∀ i, 0 < ell i) (r : Nat) (i : Fin m) : Prop :=
  ∀ M, LeavesOnly M → Has M (leaf i (hl i)) →
      ∀ j, j ≠ i → Has M (leaf j (hl j)) → ∀ P,
        Has P (leaf j (hl j)) ∧ ¬ Has P (leaf i (hl i)) →
        0 < completionWeight (objectList ell r) (project M (fun _ => true)) P →
        completionWeight (objectList ell r) (project M (fun _ => true)) P ≤
          completionWeight (objectList ell r) (project M (fun _ => true))
            (swapLabel P (leaf j (hl j)) (leaf i (hl i)))

theorem familyCard_member {G : List (VertexSet ell)} (hG : G.Nodup) :
    familyCard (fun A => A ∈ G) = G.length := by
  unfold familyCard
  rw [count_length]
  exact (perm_of_mem_iff (nodup_select (vertexSets ell).nodup _) hG (fun A =>
    ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨(vertexSets ell).full A,h⟩⟩)).length_eq

/-- Compose the actual initial rank-preserving compression, all actual
    interior processes, then the endpoint comparison at the chosen leaf. -/
theorem graph_bound_from_leaf_exchange {r : Nat} (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InRange ell r) {i : Fin m} (hw : LeafSwapBound ell hl r i)
    {F : VertexSet ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (hMeet : Intersecting F) : familyCard F ≤ (vertexStar r (leaf i (hl i))).items.length := by
  classical
  by_cases h1 : r = 1
  · subst r
    exact rank_one_family_le hRank hMeet _
  have hr₂ : 2 ≤ r := by have := hr.1; omega
  let L := select (vertexSets ell).items F
  have hn : L.Nodup := nodup_select (vertexSets ell).nodup F
  have hL : ∀ A ∈ L, RankIndependent r A :=
    fun A h => hRank A (mem_select.mp h).2
  have hI : MeetsOn L Has :=
    fun A ha B hb => hMeet (mem_select.mp ha).2 (mem_select.mp hb).2
  obtain ⟨G,hGn,hLen,hGr,hGi⟩ :=
    InitialGraph.initial_project_exact (initialMask ell) (initialMask_has_centre ell)
      (fun a k => ofPredicate_has _ _) hn hL hI
  obtain ⟨E,hE,hEL,hinit⟩ := actual_endpoint_masks_full hm hl hr hr₂
  obtain ⟨M,hM,hML,hleft⟩ := after_left_erasures hm hl hr hE hEL
  obtain ⟨T,hT,hfin⟩ := finish_leaves hm hl hr hM (hML i) hw
  have comp : CompletionDominates (objectList ell r) Has
      (project (initialMask ell) (fun _ => true)) (project T (fun _ => true)) :=
    dominates_trans hinit (dominates_trans hleft hfin)
  let path (j : Nat) : VertexSet ell → VertexSet ell :=
    if j = 0 then project (initialMask ell) (fun _ => true) else project T (fun _ => true)
  have st : ∀ j, j < 1 → CompletionDominates (objectList ell r) Has (path j) (path (j+1)) := by
    intro j hj
    have he : j = 0 := by omega
    subst j
    simpa [path] using comp
  have init : ∀ A B, A ∈ G → B ∈ G → Intersect (path 0 A) (path 0 B) := by
    intro A B ha hb
    obtain ⟨v,hv,hv'⟩ := hGi A ha B hb
    exact ⟨v,by simpa [path] using hv,by simpa [path] using hv'⟩
  have last : ∀ A ∈ objectList ell r, ∀ v, Has (path 1 A) v ↔ v = leaf i (hl i) ∧ Has A (leaf i (hl i)) := by
    intro A _ v
    simpa [path] using terminal_projection T (fun _ => true) A i (hl i) hT v
  have hfinal := graph_bound_from_stages r (leaf i (hl i)) 1 path st hGr init last
  rw [familyCard_member hGn,hLen] at hfinal
  rw [show familyCard F = L.length from count_length _ _]
  exact hfinal

end General.MainAssembly
