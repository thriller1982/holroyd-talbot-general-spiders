module

/- SPDX-License-Identifier: MIT -/
public import Init

@[expose] public section

namespace General.Budget

def armUpper (n : Nat) : Nat := (n + 1) / 3

def armCapacity (n : Nat) : Nat := n - n / 3

def oneArm (n : Nat) : Nat := if n % 3 = 1 then 1 else 0

def upper (arms : List Nat) : Nat := (arms.map armUpper).sum

def capacity (arms : List Nat) : Nat := (arms.map armCapacity).sum

def ones (arms : List Nat) : Nat := (arms.map oneArm).sum

theorem arm_capacity (n : Nat) : armCapacity n = 2 * armUpper n + oneArm n := by
  unfold armCapacity armUpper oneArm
  split <;> omega

theorem capacity_eq (arms : List Nat) : capacity arms = 2 * upper arms + ones arms := by
  induction arms with
  | nil => rfl
  | cons n rest ih =>
    change armCapacity n + capacity rest = 2 * (armUpper n + upper rest) + (oneArm n + ones rest)
    rw [arm_capacity, ih]
    omega

theorem one_le_ones {n : Nat} {arms : List Nat} (h : n ∈ arms) (hmod : n % 3 = 1) :
    1 ≤ ones arms := by
  induction arms with
  | nil => simp at h
  | cons a rest ih =>
    change 1 ≤ oneArm a + ones rest
    cases List.mem_cons.mp h with
    | inl he =>
      have : oneArm a = 1 := by simp [oneArm, ← he, hmod]
      omega
    | inr ht =>
      have := ih ht
      omega

theorem coarse_bound {arms : List Nat} {r : Nat} (h : 2 * r ≤ upper arms + 1) :
    4 * r ≤ capacity arms + 2 := by
  rw [capacity_eq]
  omega

theorem refined_bound {arms : List Nat} {r : Nat} (h : 2 * r ≤ upper arms + 1)
    (htight : (∀ n ∈ arms, n % 3 ≠ 1) → (∃ n ∈ arms, n % 3 = 2) → 2 * r ≤ upper arms)
    (hnon : ∃ n ∈ arms, n % 3 ≠ 0) : 4 * r ≤ capacity arms + 1 := by
  by_cases h1 : ∃ n ∈ arms, n % 3 = 1
  · obtain ⟨n, hn, hm⟩ := h1
    have := one_le_ones hn hm
    rw [capacity_eq]
    omega
  · have hnot : ∀ n ∈ arms, n % 3 ≠ 1 := fun n hn hm => h1 ⟨n, hn, hm⟩
    obtain ⟨n, hn, hm⟩ := hnon
    have h2 : n % 3 = 2 := by have := hnot n hn; omega
    have := htight hnot ⟨n, hn, h2⟩
    rw [capacity_eq]
    omega

theorem path_cover_bound {n d covered : Nat} (hn : covered ≤ n) (hd : covered ≤ 3 * d) :
    covered ≤ 2 * d + n / 3 := by omega

theorem path_addable_bound {n d covered : Nat} (hn : covered ≤ n) (hd : covered ≤ 3 * d) :
    armCapacity n ≤ n - covered + 2 * d := by
  have := path_cover_bound hn hd
  unfold armCapacity
  omega

theorem divisible_path_addable {n d covered : Nat} (hn : covered < n)
    (hd : covered ≤ 3 * d) (hmod : n % 3 = 0) :
    armCapacity n + 1 ≤ n - covered + 2 * d := by
  unfold armCapacity
  omega

def emptyTraceFloor (n : Nat) : Nat := if n ≤ 2 then n - 1 else n - 2

def ceilingHalf (n : Nat) : Nat := (n + 1) / 2

theorem blank_trace_arm (n : Nat) :
    armUpper n ≤ ceilingHalf (emptyTraceFloor n) := by
  unfold armUpper ceilingHalf emptyTraceFloor
  split <;> omega

theorem trace_cost_one {before after : Nat} (h : before ≤ after + 1) :
    ceilingHalf before ≤ ceilingHalf after + 1 := by
  unfold ceilingHalf
  omega

theorem residual_degree {r k U B : Nat} (hk : 2 ≤ k) (hkr : k ≤ r)
    (hr : 2 * r ≤ U + 1) (hB : U + 1 ≤ B + k) :
    2 * (r - k) + 2 ≤ B := by omega

theorem centre_new_choices {r total forbidden choices : Nat} (hr : 1 ≤ r)
    (ht : 2 * r ≤ total) (hf : forbidden ≤ r - 1) (hc : total ≤ choices + forbidden) :
    r + 1 ≤ choices := by omega

theorem uncentred_new_choices {r total forbidden choices : Nat} (hr : 2 ≤ r)
    (ht : 2 * r + 1 ≤ total) (hf : forbidden ≤ r + 1) (hc : total ≤ choices + forbidden) :
    r ≤ choices := by omega

theorem centred_new_choices {r total forbidden choices : Nat} (hr : 2 ≤ r)
    (ht : 2 * r ≤ total) (hf : forbidden ≤ r - 1) (hc : total ≤ choices + forbidden) :
    r + 1 ≤ choices := by omega

theorem at_least_sources {k sources targets edges : Nat} (hk : 0 < k)
    (hin : k * sources ≤ edges) (hout : edges ≤ k * targets) :
    sources ≤ targets := by
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hin hout) hk

end General.Budget
