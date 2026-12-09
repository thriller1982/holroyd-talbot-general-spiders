module

/- SPDX-License-Identifier: MIT -/
public import General.Model
public import General.PathFacts

@[expose] public section

namespace General
open PairSeat PathFacts

variable {m : Nat}

def armPredicate {ell : Fin m → Nat} (A : VertexSet ell) (i : Fin m) (k : Fin (ell i)) : Prop :=
  Has A (.arm i k)

private theorem arm_independent {ell : Fin m → Nat} {A : VertexSet ell} (h : Independent A)
    (i : Fin m) : PathIndependent (armPredicate A i) := by
  intro u v hu hv hc
  by_cases he : u.val = v.val
  · exact Fin.ext he
  · unfold closePath at hc
    exact (h hu hv (show Edge (.arm i u) (.arm i v) from ⟨rfl, by omega⟩)).elim

private theorem tail_dom_centre {n : Fin m → Nat} {A : VertexSet (fun i => n i + 1)}
    (hd : Dominating A) (hi : Independent A) (ho : Has A .centre) (i : Fin m) :
    PathDominates (pathTail (armPredicate A i)) := by
  intro u
  rcases hd (.arm i u.succ) with hu | ⟨t, ht, he⟩
  · exact ⟨u, hu, by unfold closePath; omega⟩
  · cases t with
    | centre => simp [Edge] at he
    | arm j k =>
      obtain ⟨h, he⟩ := he
      subst j
      revert ht he
      refine Fin.cases ?_ (fun v ht he => ?_) k
      · intro ht _
        exact (hi ho ht rfl).elim
      · exact ⟨v, ht, by unfold closePath; simp only [Fin.val_succ] at he; omega⟩

private theorem arm_dom_without_centre {ell : Fin m → Nat} {A : VertexSet ell}
    (hd : Dominating A) (ho : ¬ Has A .centre) (i : Fin m) :
    PathDominates (armPredicate A i) := by
  intro u
  rcases hd (.arm i u) with hu | ⟨t, ht, he⟩
  · exact ⟨u, hu, by unfold closePath; omega⟩
  · cases t with
    | centre => exact (ho ht).elim
    | arm j v =>
      obtain ⟨h, he⟩ := he
      subst j
      exact ⟨v, ht, by unfold closePath; omega⟩

private theorem arm_first {n : Fin m → Nat} {A : VertexSet (fun i => n i + 1)}
    (hd : Dominating A) (ho : ¬ Has A .centre) : ∃ i : Fin m, armPredicate A i 0 := by
  rcases hd .centre with h | ⟨t, ht, he⟩
  · exact (ho h).elim
  · cases t with
    | centre => exact (ho ht).elim
    | arm i k =>
      have h : k = 0 := Fin.ext he
      subst k
      exact ⟨i, ht⟩

private theorem forced_overhead (n : Nat) :
    1 + ceilThird (n-1) = ceilThird (n+1) + indicator ((n+1) % 3 = 0) := by
  classical
  unfold ceilThird
  by_cases h : (n+1) % 3 = 0 <;> simp [indicator, h] <;> omega

/-- Minimum size with the centre selected. -/
def centreRank (ell : Fin m → Nat) : Nat :=
  1 + total (indices m) (fun i => ceilThird (ell i - 1))

/-- Minimum size with the centre unselected; a first position is then required. -/
noncomputable def offRank (ell : Fin m → Nat) : Nat :=
  total (indices m) (fun i => ceilThird (ell i)) + indicator (∀ i, ell i % 3 = 0)

noncomputable def minimumRank (ell : Fin m → Nat) : Nat :=
  min (centreRank ell) (offRank ell)

private theorem with_centre_lower {n : Fin m → Nat} {A : VertexSet (fun i => n i + 1)}
    (hi : Independent A) (hd : Dominating A) (ho : Has A .centre) :
    centreRank (fun i => n i + 1) ≤ card A := by
  rw [card_arm_split]
  have hl (i : Fin m) : ceilThird (n i) ≤ count (indices (n i + 1)) (armPredicate A i) := by
    have h0 : ¬ armPredicate A i 0 := fun h => hi ho h rfl
    have h := path_domination_lower (tail_dom_centre hd hi ho i)
    rw [path_count_split]
    simpa [indicator, h0] using h
  have h := total_mono (xs := indices m) (fun i _ => hl i)
  change centreRank (fun i => n i + 1) ≤ indicator (Has A .centre) +
    total (indices m) (fun i => count (indices (n i + 1)) (armPredicate A i))
  simpa [centreRank, indicator, ho] using Nat.add_le_add_left h 1

private theorem without_centre_lower {n : Fin m → Nat} {A : VertexSet (fun i => n i + 1)}
    (hi : Independent A) (hd : Dominating A) (ho : ¬ Has A .centre) :
    offRank (fun i => n i + 1) ≤ card A := by
  obtain ⟨special, hs⟩ := arm_first hd ho
  have hl (i : Fin m) := path_domination_lower (arm_dom_without_centre hd ho i)
  have he := path_forced_lower (arm_independent hi special) (arm_dom_without_centre hd ho special) hs
  rw [forced_overhead] at he
  classical
  let extra := indicator (∀ i, (n i + 1) % 3 = 0)
  have ht := total_mono (xs := indices m)
    (f := fun i => ceilThird (n i + 1) + indicator (i = special) * extra)
    (g := fun i => count (indices (n i + 1)) (armPredicate A i)) (by
      intro i _
      by_cases h : i = special
      · subst i
        by_cases hall : ∀ i, (n i + 1) % 3 = 0
        · simpa [indicator, extra, hall, hall special] using he
        · simpa [indicator, extra, hall] using hl special
      · simpa [indicator, h] using hl i)
  rw [total_add, total_scale] at ht
  change _ + count (indices m) (fun i => i = special) * extra ≤ _ at ht
  rw [count_once (nodup_indices _) (mem_indices special), Nat.one_mul] at ht
  rw [card_arm_split]
  change offRank (fun i => n i + 1) ≤ indicator (Has A .centre) +
    total (indices m) (fun i => count (indices (n i + 1)) (armPredicate A i))
  simpa [indicator, ho, offRank, extra] using ht

noncomputable def spiderOfPaths {ell : Fin m → Nat} (centre : Prop)
    (s : (i : Fin m) → Fin (ell i) → Prop) : VertexSet ell :=
  ofPredicate (fun v => match v with | .centre => centre | .arm i k => s i k)

private theorem paths_centre_has {ell : Fin m → Nat} (o : Prop)
    (s : (i : Fin m) → Fin (ell i) → Prop) :
    Has (spiderOfPaths o s) .centre ↔ o := ofPredicate_has _ _

private theorem paths_arm_has {ell : Fin m → Nat} (o : Prop)
    (s : (i : Fin m) → Fin (ell i) → Prop) (i : Fin m) (k : Fin (ell i)) :
    Has (spiderOfPaths o s) (.arm i k) ↔ s i k := ofPredicate_has _ _

private theorem paths_independent {n : Fin m → Nat} (o : Prop)
    (s : (i : Fin m) → Fin (n i + 1) → Prop)
    (h0 : o → ∀ i, ¬ s i 0) (hI : ∀ i, PathIndependent (s i)) :
    Independent (spiderOfPaths o s) := by
  intro v w hv hw he
  cases v with
  | centre =>
    cases w with
    | centre => exact he
    | arm i k =>
      have h : k = 0 := Fin.ext he
      subst k
      exact h0 ((paths_centre_has ..).mp hv) i ((paths_arm_has ..).mp hw)
  | arm i k =>
    cases w with
    | centre =>
      have h : k = 0 := Fin.ext he
      subst k
      exact h0 ((paths_centre_has ..).mp hw) i ((paths_arm_has ..).mp hv)
    | arm j t =>
      obtain ⟨he, ht⟩ := he
      subst j
      have h := congrArg Fin.val <| hI i k t ((paths_arm_has ..).mp hv) ((paths_arm_has ..).mp hw)
        (by unfold closePath; omega)
      omega

private theorem paths_card {ell : Fin m → Nat} (o : Prop)
    (s : (i : Fin m) → Fin (ell i) → Prop) :
    card (spiderOfPaths o s) = indicator o +
      total (indices m) (fun i => count (indices (ell i)) (s i)) := by
  rw [card_arm_split, indicator_congr (paths_centre_has ..)]
  congr 1
  apply total_congr_on
  intro i _
  exact count_congr (fun k _ => paths_arm_has o s i k)

private theorem excluded_paths_dom {n : Fin m → Nat} (s : (i : Fin m) → Fin (n i + 1) → Prop)
    (h0 : ∃ i, s i 0) (hD : ∀ i, PathDominates (s i)) :
    Dominating (spiderOfPaths False s) := by
  intro v
  cases v with
  | centre =>
    obtain ⟨i, hi⟩ := h0
    exact .inr ⟨.arm i 0, (paths_arm_has ..).mpr hi, rfl⟩
  | arm i k =>
    obtain ⟨t, ht, hc⟩ := hD i k
    by_cases h : t.val = k.val
    · have h' : t = k := Fin.ext h
      exact .inl ((paths_arm_has ..).mpr (h' ▸ ht))
    · exact .inr ⟨.arm i t, (paths_arm_has ..).mpr ht, ⟨rfl, by unfold closePath at hc; omega⟩⟩

private theorem chosen_paths_ind (n : Nat) :
    PathIndependent (pathPrefix False (pathBlocks n)) := by
  intro u v hu hv hc
  revert hu hc
  refine Fin.cases (by simp [pathPrefix_head]) (fun a ha hc => ?_) u
  revert hv hc
  refine Fin.cases (by simp [pathPrefix_head]) (fun b hb hc => ?_) v
  have ha' : pathBlocks n a := by simpa [pathPrefix_tail] using ha
  have hb' : pathBlocks n b := by simpa [pathPrefix_tail] using hb
  have hc' : closePath a b := by
    unfold closePath at *
    simp only [Fin.val_succ] at hc
    omega
  rw [pathBlocks_independent n a b ha' hb' hc']

private theorem chosen_paths_dom (n : Fin m → Nat) :
    Dominating (spiderOfPaths True (fun i => pathPrefix False (pathBlocks (n i)))) := by
  intro v
  cases v with
  | centre => exact .inl ((paths_centre_has ..).mpr trivial)
  | arm i k =>
    refine Fin.cases (.inr ⟨.centre, (paths_centre_has ..).mpr trivial, rfl⟩) (fun k => ?_) k
    obtain ⟨j, hj, hc⟩ := pathBlocks_dominates (n i) k
    have hh := (paths_arm_has True (fun i => pathPrefix False (pathBlocks (n i)))
        i j.succ).mpr (by simpa [pathPrefix_tail] using hj)
    by_cases h : j.val = k.val
    · have h' : j = k := Fin.ext h
      exact .inl (h' ▸ hh)
    · exact .inr ⟨.arm i j.succ, hh, ⟨rfl, by
        unfold closePath at hc
        simp only [Fin.val_succ]
        omega⟩⟩

private theorem with_centre_witness (n : Fin m → Nat) :
    ∃ A : VertexSet (fun i => n i + 1), MaximalIndependent A ∧
      card A = centreRank (fun i => n i + 1) := by
  let s (i : Fin m) := pathPrefix False (pathBlocks (n i))
  refine ⟨spiderOfPaths True s, maximalIndependent_iff.mpr ⟨
    paths_independent True s (by intro _ _; simp [s, pathPrefix_head]) (fun i => chosen_paths_ind (n i)),
    chosen_paths_dom n⟩, ?_⟩
  rw [paths_card]
  simp [s, pathPrefix_count, pathBlocks_count, indicator, centreRank]

private theorem without_centre_witness (n : Fin m → Nat) (hm : 0 < m) :
    ∃ A : VertexSet (fun i => n i + 1), MaximalIndependent A ∧
      card A = offRank (fun i => n i + 1) := by
  classical
  have hex : ∃ special : Fin m,
      indicator ((n special + 1) % 3 = 0) = indicator (∀ i, (n i + 1) % 3 = 0) := by
    by_cases hall : ∀ i, (n i + 1) % 3 = 0
    · exact ⟨⟨0, hm⟩, by simp [indicator, hall]⟩
    · have hsome : ∃ i : Fin m, (n i + 1) % 3 ≠ 0 := by
        apply Classical.byContradiction
        intro hnone
        exact hall (fun i => Classical.byContradiction (fun h => hnone ⟨i, h⟩))
      obtain ⟨special, hs⟩ := hsome
      exact ⟨special, by simp [indicator, hs, hall]⟩
  obtain ⟨special, heq⟩ := hex
  let s (i : Fin m) (k : Fin (n i + 1)) :=
    if i = special then firstBlocks (n i) k else pathBlocks (n i + 1) k
  have hi : ∀ i, PathIndependent (s i) := by
    intro i
    by_cases h : i = special
    · simp [s, h, firstBlocks_ind]
    · simp [s, h, pathBlocks_independent]
  have hd : ∀ i, PathDominates (s i) := by
    intro i
    by_cases h : i = special
    · simp [s, h, firstBlocks_dom]
    · simp [s, h, pathBlocks_dominates]
  refine ⟨spiderOfPaths False s, maximalIndependent_iff.mpr ⟨
    paths_independent False s (fun h => h.elim) hi,
    excluded_paths_dom s ⟨special, by simpa [s] using firstBlocks_first (n special)⟩ hd⟩, ?_⟩
  rw [paths_card]
  let extra := indicator ((n special + 1) % 3 = 0)
  have he : ∀ i, count (indices (n i + 1)) (s i) =
      ceilThird (n i + 1) + indicator (i = special) * extra := by
    intro i
    by_cases h : i = special
    · subst i
      simpa [s, firstBlocks_count, extra, indicator] using forced_overhead (n special)
    · simp [s, h, pathBlocks_count, indicator]
  rw [show total (indices m) (fun i => count (indices (n i + 1)) (s i)) =
       total (indices m) (fun i => ceilThird (n i + 1) + indicator (i = special) * extra) from
       total_congr_on (fun i _ => he i)]
  rw [total_add, total_scale]
  change indicator False + (_ + count (indices m) (fun i => i = special) * extra) = _
  rw [count_once (nodup_indices _) (mem_indices special), Nat.one_mul]
  simp only [indicator, if_false, Nat.zero_add]
  rw [show extra = _ from heq]
  rfl

private theorem minimumRank_succ (n : Fin m → Nat) (hm : 0 < m) :
    MinimumMaximalSize (fun i => n i + 1) (minimumRank (fun i => n i + 1)) := by
  unfold minimumRank
  constructor
  · by_cases h : centreRank (fun i => n i + 1) ≤ offRank (fun i => n i + 1)
    · rw [Nat.min_eq_left h]
      exact with_centre_witness n
    · rw [Nat.min_eq_right (by omega)]
      exact without_centre_witness n hm
  · intro A hA
    obtain ⟨hi, hd⟩ := maximalIndependent_iff.mp hA
    by_cases ho : Has A .centre
    · exact Nat.le_trans (Nat.min_le_left ..) (with_centre_lower hi hd ho)
    · exact Nat.le_trans (Nat.min_le_right ..) (without_centre_lower hi hd ho)

theorem minimumRank_exact {ell : Fin m → Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i) :
    MinimumMaximalSize ell (minimumRank ell) := by
  let n (i : Fin m) := ell i - 1
  have hel : ell = fun i => n i + 1 := funext (fun i => by have := hl i; dsimp [n]; omega)
  rw [hel]
  exact minimumRank_succ n hm

theorem rankRange_iff_minimumRank {ell : Fin m → Nat} {r : Nat}
    (hm : 0 < m) (hl : ∀ i, 0 < ell i) :
    InRange ell r ↔ 1 ≤ r ∧ r ≤ minimumRank ell / 2 :=
  inRange_iff (minimumRank_exact hm hl)

theorem twiceRank_le_centreRank {ell : Fin m → Nat} {r : Nat}
    (hm : 0 < m) (hl : ∀ i, 0 < ell i) (hr : InRange ell r) :
    2 * r ≤ centreRank ell := by
  obtain ⟨A, hA, hc⟩ := (minimumRank_exact hm hl).1
  have h := hr.2 A hA
  rw [hc] at h
  exact Nat.le_trans h (Nat.min_le_left ..)

theorem twiceRank_le_upper_of_residues {ell : Fin m → Nat} {r : Nat}
    (hm : 0 < m) (hl : ∀ i, 0 < ell i) (hr : InRange ell r)
    (h1 : ∀ i, ell i % 3 ≠ 1) (h2 : ∃ i, ell i % 3 = 2) :
    2 * r ≤ total (indices m) (fun i => ceilThird (ell i - 1)) := by
  obtain ⟨A, hA, hc⟩ := (minimumRank_exact hm hl).1
  have h := hr.2 A hA
  rw [hc] at h
  have hoff : offRank ell = total (indices m) (fun i => ceilThird (ell i - 1)) := by
    obtain ⟨j, hj⟩ := h2
    have hn : ¬ ∀ i, ell i % 3 = 0 := fun h => by have h' := h j; omega
    unfold offRank
    simp [indicator, hn]
    apply total_congr_on
    intro i _
    have hi := hl i
    have hni := h1 i
    unfold ceilThird
    omega
  rw [← hoff]
  exact Nat.le_trans h (Nat.min_le_right ..)

end General


