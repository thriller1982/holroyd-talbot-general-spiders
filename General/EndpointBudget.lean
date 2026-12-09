module

/- SPDX-License-Identifier: MIT -/
public import General.CompletionCapacity
public import General.GraphCounts

@[expose] public section

namespace General.EndpointBudget

open PairSeat GraphCounts

variable {m : Nat} {ell : Fin m → Nat}

/-- A fixed endpoint costs at most one unit of half-length budget beyond
    the restriction imposed by merely forbidding a retained endpoint. -/
theorem arm_budget {n : Nat} (hl : 0 < n) (left right : Option Bool)
    (ht : left ≠ none → 3 ≤ n) :
    Budget.armUpper n ≤ Budget.ceilingHalf (width n false left right) +
      (indicator (left = some true) + indicator (right = some true)) := by
  classical
  cases left with
  | none =>
    cases right with
    | none => simp [width, first, lo, hi, cut, indicator, Budget.armUpper, Budget.ceilingHalf]; omega
    | some rb =>
      cases rb <;> simp [width, first, lo, hi, cut, indicator, Budget.armUpper, Budget.ceilingHalf] <;> omega
  | some lb =>
    have hn := ht (by simp)
    cases lb <;> cases right with
    | none =>
      simp [width, first, lo, hi, cut, indicator, Budget.armUpper, Budget.ceilingHalf] <;> omega
    | some rb =>
      cases rb <;> simp [width, first, lo, hi, cut, indicator, Budget.armUpper, Budget.ceilingHalf] <;> omega

def forestBudget (ell : Fin m → Nat) (left right : Fin m → Option Bool) : Nat :=
  total (indices m) (fun i => Budget.ceilingHalf (width (ell i) false (left i) (right i)))

theorem forest_budget (hl : ∀ i, 0 < ell i) {left right : Fin m → Option Bool}
    (ht : ∀ i, left i ≠ none → 3 ≤ ell i) :
    Budget.upper (armLengthList ell) ≤ forestBudget ell left right + chosenCount left right := by
  rw [upper_arms_eq ell hl]
  have h := total_mono (xs := indices m) (fun i _ => arm_budget (hl i) (left i) (right i) (ht i))
  rw [total_add] at h
  have he (n : Nat) (hn : 0 < n) : Budget.armUpper n = PathFacts.ceilThird (n-1) := by
    unfold Budget.armUpper PathFacts.ceilThird
    omega
  have hsame : total (indices m) (fun i => Budget.armUpper (ell i)) =
      total (indices m) (fun i => PathFacts.ceilThird (ell i - 1)) :=
    total_congr_on fun i _ => he (ell i) (hl i)
  rw [← hsame]
  exact h

theorem enough_coefficient_room {r k : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InRange ell r) {left right : Fin m → Option Bool}
    (ht : ∀ i, left i ≠ none → 3 ≤ ell i)
    (hk₂ : 2 ≤ k) (hkr : k ≤ r) (hkQ : chosenCount left right + 1 = k) :
    2 * (r - k) + 2 ≤ forestBudget ell left right := by
  have hB := forest_budget (right := right) hl ht
  have hC := twiceRank_le_centreRank hm hl hr
  have hU : centreRank ell = 1 + Budget.upper (armLengthList ell) := by
    rw [upper_arms_eq ell hl]
    rfl
  rw [hU] at hC
  exact Budget.residual_degree (U := Budget.upper (armLengthList ell)) hk₂ hkr (by omega) (by omega)

end General.EndpointBudget
