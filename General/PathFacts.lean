module

/- SPDX-License-Identifier: MIT. Path domination primitives from the uniform-spiders release, thriller1982 (2026). -/
public import Paired.Counting
public import General.Budget

@[expose] public section

namespace General.PathFacts
open PairSeat

def closePath {n : Nat} (u v : Fin n) : Prop :=
  u.val ≤ v.val + 1 ∧ v.val ≤ u.val + 1

def PathDominates {n : Nat} (s : Fin n → Prop) : Prop :=
  ∀ u, ∃ v, s v ∧ closePath u v

def PathIndependent {n : Nat} (s : Fin n → Prop) : Prop :=
  ∀ u v, s u → s v → closePath u v → u = v

def ceilThird (n : Nat) : Nat := (n + 2) / 3

theorem closePath_count {n : Nat} (v : Fin n) :
    count (indices n) (fun u => closePath u v) ≤ 3 := by
  let xs := select (indices n) (fun u => closePath u v)
  let f (u : Fin n) : Nat := u.val + 1 - v.val
  have hn : (xs.map f).Nodup := by
    refine nodup_map_on f (nodup_select (nodup_indices _) _) ?_
    intro u hu w hw h
    have hu' := (mem_select.mp hu).2
    have hw' := (mem_select.mp hw).2
    unfold closePath at hu' hw'
    apply Fin.ext
    dsimp [f] at h
    omega
  have hm : ∀ a ∈ xs.map f, a ∈ (indices 3).map Fin.val := by
    intro a ha
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    have hu' := (mem_select.mp hu).2
    unfold closePath at hu'
    have h : f u < 3 := by dsimp [f]; omega
    exact List.mem_map.mpr ⟨⟨f u, h⟩, mem_indices _, rfl⟩
  have h := length_le_of_subset hn hm
  simpa [count_length, xs] using h

theorem path_domination_lower {n : Nat} {s : Fin n → Prop}
    (hd : PathDominates s) : ceilThird n ≤ count (indices n) s := by
  classical
  let xs := select (indices n) s
  have hl : n ≤ total (indices n) (fun u => count xs (closePath u)) := by
    have hlen : total (indices n) (fun _ => 1) = n := by simp
    calc
      n = total (indices n) (fun _ => 1) := hlen.symm
      _ ≤ _ := by
        apply total_mono
        intro u _
        obtain ⟨v, hv, hc⟩ := hd u
        rw [count_length]
        have hm : v ∈ select xs (closePath u) :=
          mem_select.mpr ⟨mem_select.mpr ⟨mem_indices v, hv⟩, hc⟩
        cases hh : select xs (closePath u) with
        | nil => simp [hh] at hm
        | cons a l => simp
  unfold count at hl
  rw [total_comm] at hl
  have hu : total xs (fun v => count (indices n) (fun u => closePath u v)) ≤ xs.length * 3 := by
    rw [← total_const]
    exact total_mono (fun v _ => closePath_count v)
  rw [count_length]
  change ceilThird n ≤ xs.length
  unfold ceilThird
  change n ≤ total xs (fun v => count (indices n) (fun u => closePath u v)) at hl
  omega

def pathBlockPoint {n : Nat} (q : Fin (ceilThird n)) : Fin n :=
  ⟨min (3*q.val+1) (n-1), by
    have := q.isLt
    unfold ceilThird at this
    have h : 0 < n := by omega
    exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) (by omega)⟩

def pathBlocks (n : Nat) (u : Fin n) : Prop :=
  ∃ q, pathBlockPoint q = u

private theorem block_separation {n : Nat} {p q : Fin (ceilThird n)}
    (h : p.val < q.val) : (pathBlockPoint p).val + 2 ≤ (pathBlockPoint q).val := by
  have hq := q.isLt
  unfold ceilThird at hq
  change min _ _ + 2 ≤ min _ _
  have hp : min (3*p.val+1) (n-1) ≤ 3*p.val+1 := Nat.min_le_left ..
  apply Nat.le_min.mpr
  omega

theorem pathBlocks_independent (n : Nat) : PathIndependent (pathBlocks n) := by
  rintro u v ⟨p, rfl⟩ ⟨q, rfl⟩ hc
  by_cases he : p.val = q.val
  · rw [Fin.ext he]
  · have hs : p.val < q.val ∨ q.val < p.val := by omega
    unfold closePath at hc
    rcases hs with h | h <;> have := block_separation h <;> omega

theorem pathBlocks_dominates (n : Nat) : PathDominates (pathBlocks n) := by
  intro u
  have hu := u.isLt
  let q : Fin (ceilThird n) := ⟨u.val / 3, by unfold ceilThird; omega⟩
  refine ⟨pathBlockPoint q, ⟨q, rfl⟩, ?_⟩
  change u.val ≤ min (3 * (u.val / 3) + 1) (n - 1) + 1 ∧
    min (3 * (u.val / 3) + 1) (n - 1) ≤ u.val + 1
  constructor
  · by_cases h : 3 * (u.val / 3) + 1 ≤ n - 1
    · rw [Nat.min_eq_left h]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  · have := Nat.min_le_left (3 * (u.val / 3) + 1) (n - 1)
    omega

theorem pathBlocks_count (n : Nat) : count (indices n) (pathBlocks n) = ceilThird n := by
  rw [count_length]
  let xs := (indices (ceilThird n)).map pathBlockPoint
  have hn : xs.Nodup := by
    refine nodup_map_on _ (nodup_indices _) ?_
    intro p _ q _ h
    apply Fin.ext
    have hv := congrArg Fin.val h
    by_cases he : p.val = q.val
    · exact he
    · have hs : p.val < q.val ∨ q.val < p.val := by omega
      rcases hs with hl | hl <;> have := block_separation hl <;> omega
  have hp := perm_of_mem_iff (nodup_select (nodup_indices n) (pathBlocks n)) hn (by
    intro v
    rw [mem_select, List.mem_map]
    exact ⟨fun ⟨_, q, h⟩ => ⟨q, mem_indices q, h⟩,
      fun ⟨q, _, h⟩ => ⟨mem_indices v, q, h⟩⟩)
  simpa [xs] using hp.length_eq


def pathTail {n : Nat} (s : Fin (n+1) → Prop) (i : Fin n) : Prop :=
  s i.succ

def pathPrefix {n : Nat} (head : Prop) (tail : Fin n → Prop) : Fin (n+1) → Prop :=
  Fin.cases head tail

theorem pathPrefix_head {n : Nat} (head : Prop) (tail : Fin n → Prop) :
    pathPrefix head tail 0 = head := rfl

theorem pathPrefix_tail {n : Nat} (head : Prop) (tail : Fin n → Prop) (i : Fin n) :
    pathPrefix head tail i.succ = tail i := by simp [pathPrefix]

theorem path_count_split {n : Nat} (s : Fin (n+1) → Prop) :
    count (indices (n+1)) s = indicator (s 0) + count (indices n) (pathTail s) := by
  simp [indices, count, pathTail, total_map]

theorem pathPrefix_count {n : Nat} (head : Prop) (s : Fin n → Prop) :
    count (indices (n+1)) (pathPrefix head s) = indicator head + count (indices n) s := by
  rw [path_count_split, pathPrefix_head]
  congr 1

theorem pathTail_independent {n : Nat} {s : Fin (n+1) → Prop} (hi : PathIndependent s) :
    PathIndependent (pathTail s) := by
  intro u v hu hv hc
  apply Fin.ext
  have hh : closePath u.succ v.succ := by
    unfold closePath at *
    simp only [Fin.val_succ]
    omega
  have h := congrArg Fin.val (hi _ _ hu hv hh)
  simp only [Fin.val_succ] at h
  omega

theorem path_forced_lower {n : Nat} {s : Fin (n+1) → Prop}
    (hi : PathIndependent s) (hd : PathDominates s) (h0 : s 0) :
    1 + ceilThird (n-1) ≤ count (indices (n+1)) s := by
  cases n with
  | zero =>
    rw [path_count_split]
    simp [ceilThird, indicator, h0]
  | succ n =>
    have h1 : ¬ s (Fin.succ 0) := by
      intro h1
      have hh : closePath (0 : Fin (n+2)) (Fin.succ 0) := by
        simp [closePath]
      have h := congrArg Fin.val (hi _ _ h0 h1 hh)
      simp at h
    have htail : PathDominates (pathTail (pathTail s)) := by
      intro u
      obtain ⟨v, hv, hc⟩ := hd u.succ.succ
      refine Fin.cases ?_ (fun w hw hc => ?_) v hv hc
      · intro _ h
        have hbad : u.val + 2 ≤ 1 := h.1
        omega
      · refine Fin.cases ?_ (fun w hw hc => ?_) w hw hc
        · intro hw _
          exact (h1 hw).elim
        · refine ⟨w, hw, ?_⟩
          unfold closePath at *
          simp only [Fin.val_succ] at hc
          omega
    rw [path_count_split, path_count_split]
    have h := path_domination_lower htail
    have h1' : ¬ pathTail s 0 := h1
    simp [indicator, h0, h1', Nat.succ_sub_one]
    exact h

def firstBlocks : (n : Nat) → Fin (n+1) → Prop
  | 0 => fun _ => True
  | n+1 => pathPrefix True (pathPrefix False (pathBlocks n))

theorem firstBlocks_first (n : Nat) : firstBlocks n 0 := by
  cases n <;> simp [firstBlocks, pathPrefix_head]

theorem firstBlocks_dom (n : Nat) : PathDominates (firstBlocks n) := by
  cases n with
  | zero =>
    intro i
    exact ⟨i, trivial, by unfold closePath; omega⟩
  | succ n =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨0, firstBlocks_first _, by unfold closePath; omega⟩
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact ⟨0, firstBlocks_first _, by simp [closePath]⟩
      · obtain ⟨k, hk, hc⟩ := pathBlocks_dominates n j
        refine ⟨k.succ.succ, by simpa [firstBlocks, pathPrefix_tail] using hk, ?_⟩
        unfold closePath at *
        simp only [Fin.val_succ]
        omega

theorem firstBlocks_ind (n : Nat) : PathIndependent (firstBlocks n) := by
  cases n with
  | zero =>
    intro u v _ _ _
    apply Fin.ext
    have := u.isLt
    have := v.isLt
    omega
  | succ n =>
    have hbase : ∀ (k : Fin (n+1)), firstBlocks (n+1) k.succ →
        ∃ j : Fin n, k = j.succ ∧ pathBlocks n j := by
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · change pathPrefix True (pathPrefix False (pathBlocks n)) (Fin.succ 0) → _
        rw [pathPrefix_tail, pathPrefix_head]
        exact False.elim
      · simp [firstBlocks, pathPrefix_tail]
    intro u v hu hv hc
    revert hu hc
    refine Fin.cases ?_ (fun k hu hc => ?_) u
    · intro _ hc
      revert hv hc
      refine Fin.cases (by intro _ _; rfl) (fun j hv hc => ?_) v
      obtain ⟨v, rfl, _⟩ := hbase j hv
      have hbad : v.val + 2 ≤ 1 := hc.2
      omega
    · obtain ⟨u, rfl, hu⟩ := hbase k hu
      revert hv hc
      refine Fin.cases ?_ (fun j hv hc => ?_) v
      · intro _ hc
        have hbad : u.val + 2 ≤ 1 := hc.1
        omega
      · obtain ⟨v, rfl, hv⟩ := hbase j hv
        have hclose : closePath u v := by
          unfold closePath at *
          simp only [Fin.val_succ] at hc
          omega
        rw [pathBlocks_independent n u v hu hv hclose]

theorem firstBlocks_count (n : Nat) :
    count (indices (n+1)) (firstBlocks n) = 1 + ceilThird (n-1) := by
  cases n with
  | zero => simp [firstBlocks, indices, count, indicator, ceilThird]
  | succ n => simp [firstBlocks, pathPrefix_count, pathBlocks_count, indicator]




/-- Closed-neighbourhood coverage of a path. No independence hypothesis is needed. -/
def pathCovered {n : Nat} (s : Fin n → Prop) (u : Fin n) : Prop :=
  ∃ v, s v ∧ closePath u v

private theorem one_le_count_of_mem {xs : List α} {p : α → Prop} {a : α}
    (hx : a ∈ xs) (hp : p a) : 1 ≤ count xs p := by
  rw [count_length]
  have h := mem_select.mpr ⟨hx, hp⟩
  cases t : select xs p with
  | nil => simp [t] at h
  | cons b ys => simp

theorem count_partition (xs : List α) (p : α → Prop) :
    count xs p + count xs (fun x => ¬ p x) = xs.length := by
  classical
  unfold count
  rw [← total_add, ← total_one xs]
  apply total_congr_on
  intro x _
  by_cases h : p x <;> simp [indicator, h]

theorem pathCovered_le_three {n : Nat} (s : Fin n → Prop) :
    count (indices n) (pathCovered s) ≤ 3 * count (indices n) s := by
  classical
  let xs := select (indices n) s
  calc
    count (indices n) (pathCovered s) ≤ total (indices n) (fun u => count xs (closePath u)) := by
      unfold count
      apply total_mono
      intro u _
      by_cases h : pathCovered s u
      · obtain ⟨v, hv, hc⟩ := h
        have h1 := one_le_count_of_mem (mem_select.mpr ⟨mem_indices v, hv⟩) hc
        change indicator (pathCovered s u) ≤ count xs (closePath u)
        simpa only [indicator, if_pos (show pathCovered s u from ⟨v, hv, hc⟩)] using h1
      · simp [indicator, h]
    _ = total xs (fun v => count (indices n) (fun u => closePath u v)) :=
      total_comm _ _ _
    _ ≤ xs.length * 3 := by
      rw [← total_const]
      exact total_mono fun v _ => closePath_count v
    _ = 3 * count (indices n) s := by
      rw [count_length]
      exact Nat.mul_comm _ _

noncomputable def addableCount {n : Nat} (s : Fin n → Prop) : Nat :=
  count (indices n) (fun u => ¬ pathCovered s u)

theorem path_addables {n : Nat} (s : Fin n → Prop) :
    Budget.armCapacity n ≤ addableCount s + 2 * count (indices n) s := by
  have hp := count_partition (indices n) (pathCovered s)
  have hc := pathCovered_le_three s
  have hlen : (indices n).length = n := by simp
  rw [hlen] at hp
  have h := Budget.path_addable_bound (by omega : count (indices n) (pathCovered s) ≤ n) hc
  unfold addableCount
  omega

theorem path_addables_divisible {n : Nat} (s : Fin n → Prop) (hmod : n % 3 = 0)
    {y : Fin n} (hy : ¬ pathCovered s y) :
    Budget.armCapacity n + 1 ≤ addableCount s + 2 * count (indices n) s := by
  have hp := count_partition (indices n) (pathCovered s)
  have hc := pathCovered_le_three s
  have hlen : (indices n).length = n := by simp
  rw [hlen] at hp
  have ha := one_le_count_of_mem (p := fun u => ¬ pathCovered s u) (mem_indices y) hy
  have h := Budget.divisible_path_addable (by omega : count (indices n) (pathCovered s) < n) hc hmod
  unfold addableCount
  omega

/-- Addable vertices in the actual forest of noncentral arms, with the supplied per-arm choices. -/
theorem forest_addables {m : Nat} (ell : Fin m → Nat) (s : ∀ i, Fin (ell i) → Prop) :
    total (indices m) (fun i => Budget.armCapacity (ell i)) ≤
      total (indices m) (fun i => addableCount (s i)) +
        2 * total (indices m) (fun i => count (indices (ell i)) (s i)) := by
  have h := total_mono (xs := indices m) (fun i _ => (show Budget.armCapacity (ell i) ≤ addableCount (s i) + count (indices (ell i)) (s i) * 2 from by simpa only [Nat.mul_comm] using path_addables (s i)))
  rw [total_add, total_scale] at h
  simpa only [Nat.mul_comm] using h

/-- At the tight multiple-of-three boundary, a specific addable point improves the total by one. -/
theorem forest_addables_divisible {m : Nat} (ell : Fin m → Nat) (s : ∀ i, Fin (ell i) → Prop)
    (i : Fin m) (hmod : ell i % 3 = 0) {y : Fin (ell i)} (hy : ¬ pathCovered (s i) y) :
    total (indices m) (fun i => Budget.armCapacity (ell i)) + 1 ≤
      total (indices m) (fun i => addableCount (s i)) +
        2 * total (indices m) (fun i => count (indices (ell i)) (s i)) := by
  have hpoint : ∀ j ∈ indices m, Budget.armCapacity (ell j) ≤ addableCount (s j) + count (indices (ell j)) (s j) * 2 := by
    intro j _
    simpa only [Nat.mul_comm] using path_addables (s j)
  have hstrict : Budget.armCapacity (ell i) < addableCount (s i) + count (indices (ell i)) (s i) * 2 := by
    have hi := path_addables_divisible (s i) hmod hy
    omega
  have h := total_lt hpoint ⟨i, mem_indices i, hstrict⟩
  rw [total_add, total_scale] at h
  omega

end General.PathFacts
