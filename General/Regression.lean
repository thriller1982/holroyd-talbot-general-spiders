module

/- SPDX-License-Identifier: MIT -/
public import General.Rank

@[expose] public section

namespace General.Regression

open PairSeat PathFacts

def profile (a b c : Nat) (i : Fin 3) : Nat :=
  if i = 0 then a else if i = 1 then b else c

/-- Unequal arm lengths, all even; the last arm is longest. -/
def evenMixed : Fin 3 → Nat := profile 4 6 12

/-- Mixed parities and unequal odd arms; the preferred leaf is not
    the end of the longest arm or of the first arm. -/
def oddMixed : Fin 3 → Nat := profile 5 3 8

private theorem allThree {p : Fin 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) :
    ∀ i, p i := by
  intro i
  have hi := i.isLt
  have hh : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hh with h | h | h
  · have e : i = 0 := Fin.ext h
    exact e ▸ h0
  · have e : i = 1 := Fin.ext h
    exact e ▸ h1
  · have e : i = 2 := Fin.ext h
    exact e ▸ h2

theorem evenMixed_positive (i : Fin 3) : 0 < evenMixed i :=
  allThree (p := fun j => 0 < evenMixed j) (by decide) (by decide) (by decide) i

theorem oddMixed_positive (i : Fin 3) : 0 < oddMixed i :=
  allThree (p := fun j => 0 < oddMixed j) (by decide) (by decide) (by decide) i

private theorem evenMixed_formula : minimumRank evenMixed = 8 := by
  classical
  have hn : ¬ ∀ i, evenMixed i % 3 = 0 := fun h =>
    (by decide : evenMixed 0 % 3 ≠ 0) (h 0)
  have hc : centreRank evenMixed = 8 := by decide
  have ho : total (indices 3) (fun i => ceilThird (evenMixed i)) = 8 := by decide
  rw [minimumRank, hc, offRank, ho]
  simp [indicator, hn] <;> decide

private theorem oddMixed_formula : minimumRank oddMixed = 6 := by
  classical
  have hn : ¬ ∀ i, oddMixed i % 3 = 0 := fun h =>
    (by decide : oddMixed 0 % 3 ≠ 0) (h 0)
  have hc : centreRank oddMixed = 7 := by decide
  have ho : total (indices 3) (fun i => ceilThird (oddMixed i)) = 6 := by decide
  rw [minimumRank, hc, offRank, ho]
  simp [indicator, hn] <;> decide

/-- The cardinal 8 is witnessed by an actual smallest maximal independent
    set of the graph, not by an auxiliary range definition. -/
theorem evenMixed_exact_minimum : MinimumMaximalSize evenMixed 8 := by
  rw [← evenMixed_formula]
  exact minimumRank_exact (by decide) evenMixed_positive

theorem oddMixed_exact_minimum : MinimumMaximalSize oddMixed 6 := by
  rw [← oddMixed_formula]
  exact minimumRank_exact (by decide) oddMixed_positive

/-- The two unequal-arm graphs include their respective critical ranks. -/
theorem critical_rank_controls : InRange evenMixed 4 ∧ InRange oddMixed 3 := by
  rw [rankRange_iff_minimumRank (by decide) evenMixed_positive,
    rankRange_iff_minimumRank (by decide) oddMixed_positive, evenMixed_formula, oddMixed_formula]
  decide

/-- The next rank is outside the stated interval. This is not a claim
    that either graph fails the star bound at that rank. -/
theorem outside_rank_controls : ¬ InRange evenMixed 5 ∧ ¬ InRange oddMixed 4 := by
  rw [rankRange_iff_minimumRank (by decide) evenMixed_positive,
    rankRange_iff_minimumRank (by decide) oddMixed_positive, evenMixed_formula, oddMixed_formula]
  decide

/-- All-even rule: take the longest arm, which ends at a real graph leaf. -/
theorem evenMixed_preferred_control :
    PreferredArm evenMixed 2 ∧ IsLeaf (leaf (ell := evenMixed) 2 (evenMixed_positive 2)) := by
  refine ⟨Or.inr ⟨?_, ?_⟩, leaf_isLeaf 2 (evenMixed_positive 2)⟩
  · exact allThree (p := fun i => evenMixed i % 2 = 0) (by decide) (by decide) (by decide)
  · exact allThree (p := fun i => evenMixed i ≤ evenMixed 2) (by decide) (by decide) (by decide)

theorem evenMixed_reject_short_control : ¬ PreferredArm evenMixed 1 := by
  rintro (⟨h, _⟩ | ⟨_, h⟩)
  · exact (by decide : evenMixed 1 % 2 ≠ 1) h
  · exact (by decide : ¬ evenMixed 2 ≤ evenMixed 1) (h 2)

/-- With an odd arm present, the shortest odd arm is selected. -/
theorem oddMixed_preferred_control :
    PreferredArm oddMixed 1 ∧ IsLeaf (leaf (ell := oddMixed) 1 (oddMixed_positive 1)) := by
  refine ⟨Or.inl ⟨by decide, ?_⟩, leaf_isLeaf 1 (oddMixed_positive 1)⟩
  exact allThree (p := fun i => oddMixed i % 2 = 1 → oddMixed 1 ≤ oddMixed i)
    (by decide) (by decide) (by decide)

theorem oddMixed_reject_long_controls : ¬ PreferredArm oddMixed 0 ∧ ¬ PreferredArm oddMixed 2 := by
  have hOdd : ¬ ∀ i, oddMixed i % 2 = 0 := fun h =>
    (by decide : oddMixed 1 % 2 ≠ 0) (h 1)
  constructor
  · rintro (⟨_, h⟩ | ⟨he, _⟩)
    · exact (by decide : ¬ oddMixed 0 ≤ oddMixed 1) (h 1 (by decide))
    · exact hOdd he
  · rintro (⟨h, _⟩ | ⟨he, _⟩)
    · exact (by decide : oddMixed 2 % 2 ≠ 1) h
    · exact hOdd he

/-- Tight residue branch: every arm length is a multiple of three. -/
def allMultiples : Fin 3 → Nat := profile 3 6 12

theorem allMultiples_positive (i : Fin 3) : 0 < allMultiples i :=
  allThree (p := fun j => 0 < allMultiples j) (by decide) (by decide) (by decide) i

private theorem allMultiples_formula : minimumRank allMultiples = 8 := by
  classical
  have hm : ∀ i, allMultiples i % 3 = 0 :=
    allThree (p := fun j => allMultiples j % 3 = 0) (by decide) (by decide) (by decide)
  have hc : centreRank allMultiples = 8 := by decide
  have ho : total (indices 3) (fun i => ceilThird (allMultiples i)) = 7 := by decide
  rw [minimumRank, hc, offRank, ho]
  simp [indicator, hm] <;> decide

/-- The extra off-centre unit is necessary at the tight residue branch:
    all lengths multiples of three, with actual minimum 8 and r=4 legal. -/
theorem allMultiples_critical_control :
    MinimumMaximalSize allMultiples 8 ∧ InRange allMultiples 4 := by
  constructor
  · rw [← allMultiples_formula]
    exact minimumRank_exact (by decide) allMultiples_positive
  · rw [rankRange_iff_minimumRank (by decide) allMultiples_positive, allMultiples_formula]
    decide

#print axioms allMultiples_critical_control

#print axioms evenMixed_exact_minimum
#print axioms oddMixed_exact_minimum
#print axioms critical_rank_controls
#print axioms outside_rank_controls
#print axioms evenMixed_preferred_control
#print axioms evenMixed_reject_short_control
#print axioms oddMixed_preferred_control
#print axioms oddMixed_reject_long_controls

end General.Regression

