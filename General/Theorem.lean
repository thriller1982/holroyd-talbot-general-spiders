module

/- SPDX-License-Identifier: MIT -/
public import General.MainAssembly
public import General.GraphLeafWeights

@[expose] public section

namespace General

open PairSeat
open Projection WeightedErasure EndpointLabels EndpointErasure
open LeafMaskErasure LeftEndpointErasure MainAssembly

variable {m : Nat} {ell : Fin m → Nat}

/-- The preferred terminal leaf dominates every admissible local leaf
    exchange at the last stage, with both centre states in the same fibre. -/
theorem preferred_leaf_weight {r : Nat} (hl : ∀ i, 0 < ell i) {i : Fin m}
    (hi : PreferredArm ell i) : LeafSwapBound ell hl r i := by
  intro M hM hMi j hji hMj P hP hpos
  let T := swapLabel P (leaf j (hl j)) (leaf i (hl i))
  have hE := atEndpoints_of_leaves hM
  obtain ⟨A,_,he⟩ := Replacement.completion_exists_of_positive hpos
  have hp : Subset P M := he ▸ hits_submask
  have ht : Subset T M := swap_submask hp hMi
  change completionWeight (objectList ell r) (project M (fun _ => true)) P ≤
    completionWeight (objectList ell r) (project M (fun _ => true)) T
  rw [completionWeight_eq hl hE hp, completionWeight_eq hl hE ht]
  rw [leftChoice_none (P := P) hM, leftChoice_none (P := T) hM]
  change GraphLeafWeights.actualLeafWeight ell (rightChoice hl M P) r ≤
    GraphLeafWeights.actualLeafWeight ell (rightChoice hl M T) r
  have hmj : M (leaf j (hl j)) = true := hMj
  have hmi : M (leaf i (hl i)) = true := hMi
  have hpj : P (leaf j (hl j)) = true := hP.1
  have hpi : P (leaf i (hl i)) = false := bool_false_of_not_has hP.2
  have hR : rightChoice hl M P j = some true ∧ rightChoice hl M P i = some false := by
    simp [rightChoice,choice,hmj,hmi,hpj,hpi]
  have hS : rightChoice hl M T =
      GraphCounts.replaceArm
        (GraphCounts.replaceArm (rightChoice hl M P) j (some false)) i (some true) :=
    rightChoice_swap_leaves hl hji hMj hMi
  apply GraphLeafWeights.actualLeafWeight_preferred _ _ hl j i hji hi hR
  · rw [hS]
    simp [GraphCounts.replaceArm,hji]
  · intro a h₁ h₂
    rw [hS]
    simp [GraphCounts.replaceArm,h₁,h₂]

/-- Holroyd–Talbot for every finite spider with arbitrary positive integer
    arm lengths. The rank range is non-strict at its upper endpoint. The
    bound is at a shortest odd arm's leaf, or at a longest arm's leaf if all
    arms are even, with any permitted choice in the event of a tie. -/
theorem graph_holroydTalbot {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (range : InRange ell r) {i : Fin m} (hi : PreferredArm ell i)
    {F : VertexSet ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (hMeet : Intersecting F) : familyCard F ≤ (vertexStar r (leaf i (hl i))).items.length :=
  graph_bound_from_leaf_exchange hm hl range (preferred_leaf_weight hl hi) hRank hMeet

/-- The selected leaf star is itself a permitted family and has maximum
    size, including among stars at arbitrary vertices. -/
theorem graph_leaf_star_attains {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (range : InRange ell r) {i : Fin m} (hi : PreferredArm ell i) :
    Intersecting (starPredicate r (leaf i (hl i))) ∧
      (∀ A, starPredicate r (leaf i (hl i)) A → RankIndependent r A) ∧
      ∀ v : Vertex ell, (vertexStar r v).items.length ≤ (vertexStar r (leaf i (hl i))).items.length := by
  refine ⟨star_intersecting _ _,fun _ h => h.1,?_⟩
  intro v
  rw [← vertexStar_card]
  exact graph_holroydTalbot hm hl range hi (fun A h => h.1) (star_intersecting v r)

/-- An existential formulation that imposes no extra graph hypothesis
    about availability of the indicated leaf. -/
theorem graph_holroydTalbot_exists {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (range : InRange ell r) :
    ∃ z : Vertex ell, IsLeaf z ∧ ∀ (F : VertexSet ell → Prop),
      (∀ A, F A → RankIndependent r A) → Intersecting F →
      familyCard F ≤ (vertexStar r z).items.length := by
  obtain ⟨i,hi⟩ := preferredArm_exists hm ell
  exact ⟨leaf i (hl i),leaf_isLeaf i (hl i),
    fun _ hRank hMeet => graph_holroydTalbot hm hl range hi hRank hMeet⟩

end General
