module

/- SPDX-License-Identifier: MIT -/
public import General.Rank
public import General.Budget

@[expose] public section

namespace General

open PairSeat

variable {m : Nat} {ell : Fin m → Nat}

/-- A fresh vertex with no selected neighbour. For an independent input,
    adjoining it preserves independence. -/
def CanExtend (A : VertexSet ell) (v : Vertex ell) : Prop :=
  ¬ Has A v ∧ ∀ u, Has A u → ¬ Edge u v

def ArmCandidate (A : VertexSet ell) : Vertex ell → Prop
  | .centre => False
  | .arm i k => CanExtend A (.arm i k)

noncomputable def armCandidates (A : VertexSet ell) : Nat :=
  count (vertices ell).items (ArmCandidate A)

theorem canExtend_arm_iff {A : VertexSet ell} (ho : ¬ Has A .centre)
    (i : Fin m) (k : Fin (ell i)) :
    CanExtend A (.arm i k) ↔ ¬ PathFacts.pathCovered (armPredicate A i) k := by
  constructor
  · intro ⟨hk, hne⟩ hcover
    obtain ⟨w, hw, hc⟩ := hcover
    by_cases h : w.val = k.val
    · have h' : w = k := Fin.ext h
      exact hk (h' ▸ hw)
    · apply hne _ hw
      unfold PathFacts.closePath at hc
      exact ⟨rfl, by omega⟩
  · intro hcover
    refine ⟨fun hk => hcover ⟨k, hk, by unfold PathFacts.closePath; omega⟩, ?_⟩
    intro u hu he
    cases u with
    | centre => exact ho hu
    | arm j w =>
      obtain ⟨h, hf⟩ := he
      subst j
      refine hcover ⟨w, hu, ?_⟩
      unfold PathFacts.closePath
      omega

theorem armCandidates_eq {A : VertexSet ell} (ho : ¬ Has A .centre) :
    armCandidates A = total (indices m) (fun i => PathFacts.addableCount (armPredicate A i)) := by
  classical
  let B : VertexSet ell := ofPredicate (ArmCandidate A)
  have he (v : Vertex ell) : Has B v ↔ ArmCandidate A v := ofPredicate_has _ _
  have hb : card B = armCandidates A := by
    rw [card_eq_count]
    exact count_congr fun v _ => he v
  have hn : ¬ Has B .centre := fun h => (he _).mp h
  rw [← hb, card_arm_split]
  simp only [indicator, if_neg hn, Nat.zero_add]
  apply total_congr_on
  intro i _
  exact count_congr fun k _ => (he (.arm i k)).trans (canExtend_arm_iff ho i k)

theorem card_eq_armSum {A : VertexSet ell} (ho : ¬ Has A .centre) :
    card A = total (indices m) (fun i => count (indices (ell i)) (armPredicate A i)) := by
  rw [card_arm_split]
  simp only [indicator, if_neg ho, Nat.zero_add]
  rfl

def armLengthList (ell : Fin m → Nat) : List Nat := (indices m).map ell

theorem armLength_mem (ell : Fin m → Nat) (i : Fin m) :
    ell i ∈ armLengthList ell :=
  List.mem_map.mpr ⟨i, mem_indices i, rfl⟩

theorem capacity_arms_eq (ell : Fin m → Nat) :
    Budget.capacity (armLengthList ell) =
      total (indices m) (fun i => Budget.armCapacity (ell i)) := by
  change total (armLengthList ell) Budget.armCapacity = _
  rw [armLengthList, total_map]

theorem upper_arms_eq (ell : Fin m → Nat) (hl : ∀ i, 0 < ell i) :
    Budget.upper (armLengthList ell) =
      total (indices m) (fun i => PathFacts.ceilThird (ell i - 1)) := by
  change total (armLengthList ell) Budget.armUpper = _
  rw [armLengthList, total_map]
  apply total_congr_on
  intro i _
  have := hl i
  unfold Budget.armUpper PathFacts.ceilThird
  omega

theorem rank_capacity {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i) (hr : InRange ell r) :
    4 * r ≤ Budget.capacity (armLengthList ell) + 2 := by
  apply Budget.coarse_bound
  rw [upper_arms_eq ell hl, Nat.add_comm]
  exact twiceRank_le_centreRank hm hl hr

theorem rank_capacity_refined {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i) (hr : InRange ell r)
    (hnon : ∃ i, ell i % 3 ≠ 0) : 4 * r ≤ Budget.capacity (armLengthList ell) + 1 := by
  refine Budget.refined_bound ?_ ?_ ?_
  · rw [upper_arms_eq ell hl, Nat.add_comm]
    exact twiceRank_le_centreRank hm hl hr
  · intro h1 h2
    rw [upper_arms_eq ell hl]
    obtain ⟨n, hn, hm2⟩ := h2
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hn
    exact twiceRank_le_upper_of_residues hm hl hr (fun i => h1 (ell i) (armLength_mem ell i)) ⟨j, hm2⟩
  · obtain ⟨i, hi⟩ := hnon
    exact ⟨ell i, armLength_mem ell i, hi⟩

theorem actual_arm_addables {A : VertexSet ell} (ho : ¬ Has A .centre) :
    Budget.capacity (armLengthList ell) ≤ armCandidates A + 2 * card A := by
  rw [capacity_arms_eq, armCandidates_eq ho, card_eq_armSum ho]
  exact PathFacts.forest_addables ell (armPredicate A)

theorem actual_arm_addables_marked {A : VertexSet ell} (ho : ¬ Has A .centre)
    {i : Fin m} {k : Fin (ell i)} (hmod : ell i % 3 = 0) (hy : CanExtend A (.arm i k)) :
    Budget.capacity (armLengthList ell) + 1 ≤ armCandidates A + 2 * card A := by
  rw [capacity_arms_eq, armCandidates_eq ho, card_eq_armSum ho]
  exact PathFacts.forest_addables_divisible ell (armPredicate A) i hmod ((canExtend_arm_iff ho i k).mp hy)

/-- Part of the actual centre-on erasure certificate, before the bad labels are excluded. -/
theorem enough_after_drop {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InRange ell r) {A : VertexSet ell} (ho : ¬ Has A .centre) (hc : card A = r - 1) :
    2 * r ≤ armCandidates A := by
  have hcap := rank_capacity hm hl hr
  have hlocal := actual_arm_addables ho
  have hn := hr.1
  omega

/-- Part of the actual centre-off internal erasure certificate. The point
    that was deleted is a genuine available point, not just a label. -/
theorem enough_after_marked_drop {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InRange ell r) {A : VertexSet ell} (ho : ¬ Has A .centre) (hc : card A = r - 1)
    {i : Fin m} {k : Fin (ell i)} (hy : CanExtend A (.arm i k)) :
    2 * r + 1 ≤ armCandidates A := by
  classical
  have hn := hr.1
  by_cases hnon : ∃ j, ell j % 3 ≠ 0
  · have hcap := rank_capacity_refined hm hl hr hnon
    have hlocal := actual_arm_addables ho
    omega
  · have hmod : ell i % 3 = 0 := by
      exact Classical.byContradiction (fun ht => hnon ⟨i, ht⟩)
    have hcap := rank_capacity hm hl hr
    have hlocal := actual_arm_addables_marked ho hmod hy
    omega

end General
