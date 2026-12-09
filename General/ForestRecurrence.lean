module

/- SPDX-License-Identifier: MIT -/
public import General.GraphCounts
public import General.Binomial

@[expose] public section

namespace General.ForestRecurrence

open PairSeat PathFacts GraphCounts Binomial

/-- A rank-weighted sum over the actual independent subsets of a path. -/
noncomputable def pathMoment (n : Nat) (f : Nat → Nat) : Nat :=
  total (select (propWords n).items PathIndependent)
    (fun A => f (count (indices n) A))

private theorem requirements_last (n : Nat) (b : Bool) (A : Fin (n + 1) → Prop) :
    Requirements false none (some b) A ↔ (A (Fin.last n) ↔ b = true) := by
  constructor
  · intro h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, iff_false]
      exact (h.2.2 (Fin.last n) (by simp)).2 rfl
    | true =>
      simp only [iff_true]
      exact (h.2.2 (Fin.last n) (by simp)).1 rfl
  · intro h
    refine ⟨fun _ _ => Nat.zero_le _, ?_, ?_⟩
    · intro k hk
      simp
    · intro k hk
      have he : k = Fin.last n := Fin.ext (by simpa using hk)
      subst k
      cases b
      · simp_all
      · simp_all

private theorem pathMoment_last (n : Nat) (b : Bool) (f : Nat → Nat) :
    total (select (propWords (n + 1)).items
      (fun A => PathIndependent A ∧ (A (Fin.last n) ↔ b = true)))
      (fun A => f (count (indices (n + 1)) A)) =
    pathMoment (width (n + 1) false none (some b))
      (fun j => f (indicator (b = true) + j)) := by
  classical
  let w := width (n + 1) false none (some b)
  let en : (Fin w → Prop) → Fin (n + 1) → Prop := extend false none (some b)
  let S := select (propWords w).items PathIndependent
  let T := select (propWords (n + 1)).items
    (fun A => PathIndependent A ∧ (A (Fin.last n) ↔ b = true))
  have hl : (none : Option Bool) ≠ none → 3 ≤ n + 1 := by simp
  have hc : Compatible (n + 1) false none (some b) := compatible_off hl
  have he (A B : Fin w → Prop) (h : en A = en B) : A = B := by
    have hh := congrArg (restrict (n := n + 1) false none (some b)) h
    simpa only [en, restrict_extend] using hh
  have hp : (S.map en).Perm T := by
    apply perm_of_mem_iff
      (nodup_map_on en (nodup_select (propWords w).nodup _) (fun A _ B _ hab => he A B hab))
      (nodup_select (propWords (n + 1)).nodup _)
    intro A
    simp only [S, T, List.mem_map, mem_select, Listing.full, true_and, en]
    rw [← requirements_last n b A, valid_arm_iff (by omega : 0 < n + 1) hl]
    simp [hc] <;> rfl
  change total T _ = total S _
  rw [← total_perm hp, total_map]
  apply total_congr_on
  intro B _
  have hh := count_extend (by omega : 0 < n + 1) hl hc B
  have hi : indicator ((some b : Option Bool) = some true) = indicator (b = true) := by
    simp [indicator]
  have hz : indicator ((none : Option Bool) = some true) = 0 := by simp [indicator]
  dsimp only [en]
  rw [hh, hi, hz, Nat.zero_add]

theorem pathMoment_succ (n : Nat) (f : Nat → Nat) :
    pathMoment (n + 1) f = pathMoment n f + pathMoment (n - 1) (fun j => f (j + 1)) := by
  classical
  have h0 := pathMoment_last n false f
  have h1 := pathMoment_last n true f
  simp [width, hi, lo, first, cut, indicator, Nat.add_comm] at h0 h1
  unfold pathMoment at *
  rw [← h0, ← h1]
  rw [total_select, total_select, total_select, ← total_add]
  apply total_congr_on
  intro A _
  by_cases ha : PathIndependent A <;>
    by_cases hz : A (Fin.last n) <;> simp [ha, hz, indicator]

theorem pathMoment_zero (f : Nat → Nat) : pathMoment 0 f = f 0 := by
  classical
  let E : Fin 0 → Prop := fun i => Fin.elim0 i
  have hE (A : Fin 0 → Prop) : A = E := funext (fun i => Fin.elim0 i)
  have hP : (propWords 0).items.Perm [E] := by
    apply perm_of_mem_iff (propWords 0).nodup (by simp)
    intro A
    simp [hE A, Listing.full]
  unfold pathMoment
  rw [total_select, total_perm hP]
  have hi : PathIndependent E := fun u => Fin.elim0 u
  simp [hi, indicator, count, indices]

theorem pathMoment_add (n : Nat) (f g : Nat → Nat) :
    pathMoment n (fun j => f j + g j) = pathMoment n f + pathMoment n g := by
  exact total_add _ _ _

theorem pathMoment_split (n : Nat) (f : Nat → Nat) :
    pathMoment (n + 2) f =
      pathMoment n f + pathMoment n (fun j => f (j + 1)) +
        pathMoment (n - 1) (fun j => f (j + 1)) := by
  rw [pathMoment_succ (n + 1), pathMoment_succ n]
  simp only [Nat.add_sub_cancel]
  omega

abbrev Table {m : Nat} (w : Fin m → Nat) := (i : Fin m) → Fin (w i) → Prop

def IndependentTable {m : Nat} {w : Fin m → Nat} (B : Table w) : Prop :=
  ∀ i, PathIndependent (B i)

noncomputable def tableRank {m : Nat} {w : Fin m → Nat} (B : Table w) : Nat :=
  total (indices m) (fun i => count (indices (w i)) (B i))

/-- Rank-weighted sum over the actual disjoint-path forest. -/
noncomputable def forestMoment {m : Nat} (w : Fin m → Nat) (f : Nat → Nat) : Nat :=
  total (dependentFunctions (fun i => propWords (w i))).items
    (fun B => indicator (IndependentTable B) * f (tableRank B))

theorem forestCard_eq_moment {m : Nat} (w : Fin m → Nat) (q : Nat) :
    forestCard w q = forestMoment w (fun j => indicator (j = q)) := by
  classical
  unfold forestCard forestMoment count
  apply total_congr_on
  intro B _
  change indicator (IndependentTable B ∧ tableRank B = q) =
    indicator (IndependentTable B) * indicator (tableRank B = q)
  by_cases h : IndependentTable B <;> simp [h, indicator]

private def consTable {m : Nat} {w : Fin (m + 1) → Nat} (A : Fin (w 0) → Prop)
    (B : Table (fun i : Fin m => w i.succ)) : Table w :=
  Fin.cases (motive := fun i => Fin (w i) → Prop) A B

private theorem indep_consTable {m : Nat} {w : Fin (m + 1) → Nat}
    (A : Fin (w 0) → Prop) (B : Table (fun i : Fin m => w i.succ)) :
    IndependentTable (consTable A B) ↔ PathIndependent A ∧ IndependentTable B := by
  constructor
  · intro h
    exact ⟨h 0, fun i => h i.succ⟩
  · rintro ⟨ha, hb⟩ i
    exact Fin.cases (motive := fun i => PathIndependent (consTable A B i)) ha hb i

private theorem rank_consTable {m : Nat} {w : Fin (m + 1) → Nat}
    (A : Fin (w 0) → Prop) (B : Table (fun i : Fin m => w i.succ)) :
    tableRank (consTable A B) = count (indices (w 0)) A + tableRank B := by
  unfold tableRank
  rw [indices, total_cons, total_map]
  rfl

theorem forestMoment_zero (w : Fin 0 → Nat) (f : Nat → Nat) :
    forestMoment w f = f 0 := by
  classical
  let E : Table w := fun i => Fin.elim0 i
  have he : IndependentTable E := fun i => Fin.elim0 i
  change total [E] (fun B => indicator (IndependentTable B) * f (tableRank B)) = _
  simp [he, indicator, tableRank, indices]

theorem forestMoment_add {m : Nat} (w : Fin m → Nat) (f g : Nat → Nat) :
    forestMoment w (fun j => f j + g j) = forestMoment w f + forestMoment w g := by
  unfold forestMoment
  simp only [Nat.mul_add, total_add]

theorem forestMoment_succ {m : Nat} (w : Fin (m + 1) → Nat) (f : Nat → Nat) :
    forestMoment w f = pathMoment (w 0) (fun d =>
      forestMoment (fun i : Fin m => w i.succ) (fun e => f (d + e))) := by
  classical
  let L := (propWords (w 0)).items
  let R := (dependentFunctions (fun i : Fin m => propWords (w i.succ))).items
  change total ((CountingPair L R).map (fun p => consTable (w := w) p.1 p.2)) _ = _
  rw [total_map, total_countingPair]
  unfold pathMoment
  rw [total_select]
  apply total_congr_on
  intro A _
  unfold forestMoment
  by_cases ha : PathIndependent A
  · simp only [indicator, if_pos ha, Nat.one_mul]
    apply total_congr_on
    intro B _
    simp only [indep_consTable, ha, true_and, rank_consTable]
  · have hzero :
        total R (fun B => indicator (IndependentTable (consTable (w := w) A B)) *
          f (tableRank (consTable A B))) = total R (fun _ => 0) := by
      apply total_congr_on
      intro B _
      have hn : ¬ IndependentTable (consTable A B) := fun h => ha ((indep_consTable A B).mp h).1
      simp [hn, indicator]
    change total R _ = _
    rw [hzero, total_const]
    simp [ha, indicator]

#print axioms forestMoment_succ

/-- When the centre is selected, remove the first vertex from exactly the
marked paths. No other vertices are removed. -/
def stateWidths (center : Bool) : (ns : List (Bool × Nat)) → Fin ns.length → Nat
  | [] => fun i => Fin.elim0 i
  | (head, n) :: ns =>
    Fin.cases (if center && head then n - 1 else n) (stateWidths center ns)

noncomputable def stateCard (ns : List (Bool × Nat)) (center : Bool) (k : Nat) : Nat :=
  forestCard (stateWidths center ns) k

private theorem forestMoment_zeroWeight {m : Nat} (w : Fin m → Nat) :
    forestMoment w (fun _ => 0) = 0 := by
  simp [forestMoment, total_const]

private theorem pathMoment_zeroWeight (n : Nat) : pathMoment n (fun _ => 0) = 0 := by
  simp [pathMoment, total_const]

private theorem forestMoment_shiftRank {m : Nat} (w : Fin m → Nat) (k : Nat) :
    forestMoment w (fun d => indicator (d + 1 = k)) = shiftCoeff (forestCard w) k := by
  cases k with
  | zero =>
    have he : (fun d : Nat => indicator (d + 1 = 0)) = fun _ => 0 := by
      funext d
      simp [indicator]
    rw [he, forestMoment_zeroWeight]
    rfl
  | succ k =>
    rw [shiftCoeff, forestCard_eq_moment]
    congr 1
    funext d
    simp

private theorem stateCard_cons (marked center : Bool) (n : Nat) (ns : List (Bool × Nat)) (k : Nat) :
    stateCard ((marked, n) :: ns) center k =
      pathMoment (if center && marked then n - 1 else n) (fun d =>
        forestMoment (stateWidths center ns) (fun e => indicator (d + e = k))) := by
  unfold stateCard
  rw [forestCard_eq_moment, forestMoment_succ]
  rfl

private theorem tailRankMoment (ns : List (Bool × Nat)) (center : Bool) (k : Nat) :
    forestMoment (stateWidths center ns) (fun e => indicator (0 + e = k)) =
      stateCard ns center k := by
  simp [stateCard, forestCard_eq_moment]

private theorem tailRankMoment_shift (ns : List (Bool × Nat)) (center : Bool) (k : Nat) :
    forestMoment (stateWidths center ns) (fun e => indicator ((0 + 1) + e = k)) =
      shiftCoeff (stateCard ns center) k := by
  simp only [Nat.zero_add, Nat.add_comm 1]
  exact forestMoment_shiftRank _ _

private theorem prefixRankMoment_shift (ns : List (Bool × Nat)) (center : Bool) (n k : Nat) :
    pathMoment n (fun d => forestMoment (stateWidths center ns)
        (fun e => indicator ((d + 1) + e = k))) =
      shiftCoeff (stateCard ((false, n) :: ns) center) k := by
  cases k with
  | zero =>
    have he (d : Nat) : (fun e : Nat => indicator ((d + 1) + e = 0)) = fun _ => 0 := by
      funext e
      have hh : (d + 1) + e ≠ 0 := by omega
      simp [indicator, hh]
    simp only [he, forestMoment_zeroWeight, pathMoment_zeroWeight, shiftCoeff]
  | succ k =>
    rw [shiftCoeff, stateCard_cons]
    simp only [Bool.and_false, Bool.false_eq_true, if_false]
    congr 1
    funext d
    congr 1
    funext e
    have hh : (d + 1) + e = k + 1 ↔ d + e = k := by omega
    rw [hh]

theorem stateCard_nil (center : Bool) (k : Nat) :
    stateCard [] center k = shiftedChoose 0 0 k := by
  unfold stateCard
  rw [forestCard_eq_moment, forestMoment_zero]
  cases k <;> simp [shiftedChoose, choose, indicator]

theorem stateCard_size_zero (marked center : Bool) (ns : List (Bool × Nat)) (k : Nat) :
    stateCard ((marked, 0) :: ns) center k = stateCard ns center k := by
  rw [stateCard_cons]
  have h : (if center && marked then 0 - 1 else 0) = 0 := by simp
  rw [h, pathMoment_zero, tailRankMoment]

theorem stateCard_size_one (marked center : Bool) (ns : List (Bool × Nat)) (k : Nat) :
    stateCard ((marked, 1) :: ns) center k = stateCard ns center k +
      if center && marked then 0 else shiftCoeff (stateCard ns center) k := by
  rw [stateCard_cons]
  cases h : center && marked
  · simp only [h, Bool.false_eq_true, if_false]
    rw [pathMoment_succ 0]
    simp only [Nat.zero_sub, pathMoment_zero, tailRankMoment, tailRankMoment_shift]
  · simp only [h, if_true, Nat.reduceSub, pathMoment_zero, tailRankMoment, Nat.add_zero]

theorem stateCard_size_two (marked center : Bool) (ns : List (Bool × Nat)) (k : Nat) :
    stateCard ((marked, 2) :: ns) center k = stateCard ns center k +
      (if center && marked then 0 else shiftCoeff (stateCard ns center) k) +
      shiftCoeff (stateCard ns center) k := by
  rw [stateCard_cons]
  cases h : center && marked
  · simp only [h, Bool.false_eq_true, if_false]
    rw [pathMoment_split 0]
    simp only [Nat.zero_sub, pathMoment_zero, tailRankMoment, tailRankMoment_shift]
  · simp only [h, if_true, Nat.reduceSub, Nat.add_zero]
    rw [pathMoment_succ 0]
    simp only [Nat.zero_sub, pathMoment_zero, tailRankMoment, tailRankMoment_shift]

theorem stateCard_three_plus (marked center : Bool) (n : Nat) (ns : List (Bool × Nat)) (k : Nat) :
    stateCard ((marked, n + 3) :: ns) center k =
      stateCard ((false, n + 1) :: ns) center k +
      (if center && marked then 0 else shiftCoeff (stateCard ((false, n + 1) :: ns) center) k) +
      shiftCoeff (stateCard ((false, n) :: ns) center) k := by
  rw [stateCard_cons (ns := ns) (n := n + 3)]
  cases h : center && marked
  · simp only [h, Bool.false_eq_true, if_false]
    rw [show n + 3 = (n + 1) + 2 from by omega, pathMoment_split]
    simp only [Nat.add_sub_cancel, prefixRankMoment_shift]
    rw [stateCard_cons (ns := ns) (n := n + 1)]
    simp
  · simp only [h, if_true, Nat.add_zero]
    rw [show n + 3 - 1 = (n + 1) + 1 from by omega, pathMoment_succ]
    simp only [Nat.add_sub_cancel, prefixRankMoment_shift]
    rw [stateCard_cons (ns := ns) (n := n + 1)]
    simp

private def slots (ns : List (Bool × Nat)) : Nat := (ns.map fun p => p.2 + 1).sum

theorem stateCard_eq_splitForestCoeff (ns : List (Bool × Nat)) (center : Bool) (k : Nat) :
    stateCard ns center k = splitForestCoeff ns center k := by
  match ns with
  | [] => rw [stateCard_nil, splitForestCoeff]
  | (b, 0) :: ns =>
    rw [stateCard_size_zero, splitForestCoeff]
    exact stateCard_eq_splitForestCoeff ns center k
  | (b, 1) :: ns =>
    rw [stateCard_size_one, splitForestCoeff]
    have h : stateCard ns center = splitForestCoeff ns center := by
      funext j
      exact stateCard_eq_splitForestCoeff ns center j
    rw [h]
  | (b, 2) :: ns =>
    rw [stateCard_size_two, splitForestCoeff]
    have h : stateCard ns center = splitForestCoeff ns center := by
      funext j
      exact stateCard_eq_splitForestCoeff ns center j
    rw [h]
  | (b, n + 3) :: ns =>
    rw [stateCard_three_plus, splitForestCoeff]
    have h0 : stateCard ((false, n) :: ns) center = splitForestCoeff ((false, n) :: ns) center := by
      funext j
      exact stateCard_eq_splitForestCoeff ((false, n) :: ns) center j
    have h1 : stateCard ((false, n + 1) :: ns) center = splitForestCoeff ((false, n + 1) :: ns) center := by
      funext j
      exact stateCard_eq_splitForestCoeff ((false, n + 1) :: ns) center j
    rw [h0, h1]
termination_by slots ns
decreasing_by all_goals simp [slots] <;> omega

theorem optionalCenterCoeff_actual (ns : List Nat) (center : Bool) (k : Nat) :
    optionalCenterCoeff ns center k =
      stateCard (ns.map fun n => (true, n)) false k +
        if center then shiftCoeff (stateCard (ns.map fun n => (true, n)) true) k else 0 := by
  have h : stateCard (ns.map fun n => (true, n)) true =
      splitForestCoeff (ns.map fun n => (true, n)) true := by
    funext j
    apply stateCard_eq_splitForestCoeff
  rw [h, stateCard_eq_splitForestCoeff]
  rfl

#print axioms optionalCenterCoeff_actual

private theorem forestMoment_marked {m : Nat} (w : Fin m → Nat) (center : Bool)
    (f : Nat → Nat) :
    forestMoment (stateWidths center ((indices m).map fun i => (true, w i))) f =
      forestMoment (fun i => if center then w i - 1 else w i) f := by
  induction m generalizing f with
  | zero =>
    change forestMoment (m := 0) _ f = forestMoment (m := 0) _ f
    exact (forestMoment_zero _ _).trans (forestMoment_zero _ _).symm
  | succ m ih =>
    rw [indices, List.map_cons, List.map_map, forestMoment_succ, forestMoment_succ]
    change pathMoment (if center && true then w 0 - 1 else w 0)
      (fun r => forestMoment (stateWidths center ((indices m).map fun i => (true, w i.succ)))
        (fun s => f (r + s))) =
      pathMoment (if center then w 0 - 1 else w 0)
        (fun r => forestMoment (fun i : Fin m => if center then w i.succ - 1 else w i.succ)
          (fun s => f (r + s)))
    simp only [Bool.and_true]
    congr 1
    funext r
    exact ih (fun i : Fin m => w i.succ) (fun s => f (r + s))

theorem stateCard_marked {m : Nat} (w : Fin m → Nat) (center : Bool) (k : Nat) :
    stateCard ((indices m).map fun i => (true, w i)) center k =
      forestCard (fun i => if center then w i - 1 else w i) k := by
  unfold stateCard
  rw [forestCard_eq_moment, forestCard_eq_moment]
  exact forestMoment_marked w center _

/-- The actual independent-set count of the path forest, augmented by an
    optional centre adjacent to the first point of each nonempty path. -/
noncomputable def centerCard {m : Nat} (w : Fin m → Nat) (centerAllowed : Bool) (k : Nat) : Nat :=
  forestCard w k + if centerAllowed then shiftCoeff (forestCard (fun i => w i - 1)) k else 0

theorem optionalCenterCoeff_eq_centerCard {m : Nat} (w : Fin m → Nat) (centerAllowed : Bool) (k : Nat) :
    optionalCenterCoeff ((indices m).map w) centerAllowed k = centerCard w centerAllowed k := by
  rw [optionalCenterCoeff_actual, List.map_map]
  simp only [Function.comp_def, stateCard_marked, Bool.false_eq_true, if_false]
  have h : stateCard ((indices m).map fun i => (true, w i)) true =
      forestCard (fun i => w i - 1) := by
    funext j
    exact stateCard_marked w true j
  rw [h]
  rfl

theorem centerCard_step {m : Nat} (w : Fin m → Nat) (centerAllowed : Bool) (k : Nat)
    (h : 2 * k + 2 ≤ total (indices m) (fun i => (w i + 1) / 2)) :
    centerCard w centerAllowed k ≤ centerCard w centerAllowed (k + 1) := by
  rw [← optionalCenterCoeff_eq_centerCard, ← optionalCenterCoeff_eq_centerCard]
  apply optionalCenterCoeff_step
  simpa only [forestCapacity, List.map_map, Function.comp_def, total] using h

/-- Positive boundary control: four 2-point paths have capacity 4, exactly
    the boundary for the comparison of ranks one and two. -/
theorem centerCard_boundary_control :
    centerCard (fun _ : Fin 4 => 2) true 1 ≤ centerCard (fun _ : Fin 4 => 2) true 2 :=
  centerCard_step (fun _ : Fin 4 => 2) true 1 (by decide)

/-- The capacity restriction cannot simply be dropped, even for two paths
    of length one and an allowed centre. -/
theorem centerCard_outside_control :
    centerCard (fun _ : Fin 2 => 1) true 2 < centerCard (fun _ : Fin 2 => 1) true 1 := by
  rw [← optionalCenterCoeff_eq_centerCard, ← optionalCenterCoeff_eq_centerCard]
  change optionalCenterCoeff [1, 1] true 2 < optionalCenterCoeff [1, 1] true 1
  simp [optionalCenterCoeff, splitForestCoeff, shiftCoeff, shiftedChoose, choose]

#print axioms centerCard_step
#print axioms centerCard_boundary_control
#print axioms centerCard_outside_control

#print axioms pathMoment_split

end General.ForestRecurrence

