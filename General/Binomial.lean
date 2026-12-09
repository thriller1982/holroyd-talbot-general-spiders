module

/- SPDX-License-Identifier: MIT -/
public import Init

@[expose] public section

/-!
Pascal slopes give the coefficient comparison for a Boolean cube together with
its centre-selected subcube. Only elementary integer and natural arithmetic is
used. At the edges of Pascal's triangle nonexistent coefficients are zero.
-/

namespace General.Binomial

/-- Ordinary binomial coefficient, with zero outside its row. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

@[simp] theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
@[simp] theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_pascal (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [choose_pascal, ih (by omega : n < k), ih (by omega : n < k + 1)]

@[simp] theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose_pascal, ih, choose_eq_zero_of_lt (by omega : n < n + 1)]

theorem choose_reflect {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hk : k = n
      · subst k
        simp
      · have hk' : k + 1 ≤ n := by omega
        have h1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
        have h2 : (n - (k + 1)) + 1 = n - k := by omega
        rw [h1, choose_pascal, h2, ih hk', ih (by omega : k ≤ n), choose_pascal]
        omega

def prev (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => choose n k

/-- The signed difference of consecutive coefficients in row `n`. -/
def slope (n k : Nat) : Int := (choose n k : Int) - (prev n k : Int)

@[simp] theorem slope_zero (n : Nat) : slope n 0 = 1 := by simp [slope, prev]

theorem slope_pascal (n k : Nat) :
    slope (n + 1) (k + 1) = slope n k + slope n (k + 1) := by
  cases k with
  | zero =>
    simp only [slope, prev, choose_zero, choose_pascal]
    omega
  | succ k =>
    simp only [slope, prev, choose_pascal]
    omega

/-- Reflection reverses a Pascal slope, including both boundary slopes. -/
theorem slope_reflect {n k : Nat} (h : k ≤ n + 1) :
    slope n (n + 1 - k) = -slope n k := by
  cases k with
  | zero =>
    simp [slope, prev, choose_eq_zero_of_lt (by omega : n < n + 1)]
  | succ k =>
    by_cases hk : k = n
    · subst k
      simp [slope, prev, choose_eq_zero_of_lt (by omega : n < n + 1)]
    · have h1 : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
      have h2 : (n - (k + 1)) + 1 = n - k := by omega
      rw [h1]
      simp only [slope, prev, h2, choose_reflect (by omega : k + 1 ≤ n),
        choose_reflect (by omega : k ≤ n)]
      omega

/-- The slope is nonnegative up to and including the symmetry axis. -/
theorem slope_nonneg {n k : Nat} (h : 2 * k ≤ n + 1) : 0 ≤ slope n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst k
    simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases he : 2 * (k + 1) = n + 1 + 1
      · have hs := slope_reflect (n := n + 1) (k := k + 1) (by omega)
        have hi : n + 1 + 1 - (k + 1) = k + 1 := by omega
        rw [hi] at hs
        omega
      · rw [slope_pascal]
        have hl := ih (k := k) (by omega)
        have hr := ih (k := k + 1) (by omega)
        omega

private theorem slope_up {n k : Nat} (h : 2 * k ≤ n + 1) :
    slope n k ≤ slope (n + 1) k := by
  cases k with
  | zero => simp
  | succ k =>
    rw [slope_pascal]
    have hl := slope_nonneg (n := n) (k := k) (by omega)
    omega

private theorem slope_up_many {n k d : Nat} (h : 2 * k ≤ n + 1) :
    slope n k ≤ slope (n + d) k := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hu := slope_up (n := n + d) (k := k) (by omega)
    rw [← Nat.add_assoc]
    omega

private theorem slope_down {n k : Nat} (h : 2 * (k + 1) ≤ n + 1) :
    slope n k ≤ slope (n + 1) (k + 1) := by
  rw [slope_pascal]
  have hr := slope_nonneg (n := n) (k := k + 1) h
  omega

private theorem slope_down_many {n k d : Nat} (h : 2 * (k + d) ≤ n + d) :
    slope n k ≤ slope (n + d) (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd := slope_down (n := n + d) (k := k + d) (by omega)
    have hi := ih (by omega)
    simp only [← Nat.add_assoc]
    omega

/-- Adjacent-coefficient comparison for `(1+x)^t+x(1+x)^b`.
No upper bound on `b` is needed for a positive comparison rank. -/
theorem augmented_cube_coeff_le {t b u : Nat} (hu : 1 ≤ u) (ht : 2 * u + 2 ≤ t) :
    choose t u + choose b (u - 1) ≤ choose t (u + 1) + choose b u := by
  have hp : prev b u = choose b (u - 1) := by
    have hex : u - 1 + 1 = u := by omega
    calc
      prev b u = prev b (u - 1 + 1) := congrArg (prev b) hex.symm
      _ = choose b (u - 1) := rfl
  have hs : 0 ≤ slope t (u + 1) + slope b u := by
    have hpos := slope_nonneg (n := t) (k := u + 1) (by omega)
    by_cases hside : 2 * u ≤ b + 1
    · have hb := slope_nonneg hside
      omega
    · by_cases hlarge : u ≤ b + 1
      · let k := b + 1 - u
        have hk : 2 * k ≤ b + 1 := by dsimp [k]; omega
        have hsref : slope b k = -slope b u := slope_reflect hlarge
        have hup := slope_up_many (d := 2) hk
        let d := u + 1 - k
        have hdown : 2 * (k + d) ≤ (b + 2) + d := by dsimp [d, k]; omega
        have hnext := slope_down_many hdown
        have hi : k + d = u + 1 := by dsimp [k, d]; omega
        have hn : (b + 2) + d = 2 * u + 2 := by dsimp [k, d]; omega
        rw [hi, hn] at hnext
        have hlast := slope_up_many (n := 2 * u + 2) (k := u + 1)
          (d := t - (2 * u + 2)) (by omega)
        have he : 2 * u + 2 + (t - (2 * u + 2)) = t := by omega
        rw [he] at hlast
        omega
      · have hbu := choose_eq_zero_of_lt (by omega : b < u)
        have hbp := choose_eq_zero_of_lt (by omega : b < u - 1)
        have hs0 : slope b u = 0 := by
          simp [slope, hp, hbu, hbp]
        omega
  unfold slope at hs
  rw [hp] at hs
  simp only [prev] at hs
  omega

/-- At rank zero the centre-selected term contributes one at rank one. -/
theorem augmented_cube_zero_le (t b : Nat) :
    choose t 0 ≤ choose t 1 + choose b 0 := by
  simp

/-- Unaugmented cubes have nondecreasing adjacent coefficients in this range. -/
theorem cube_coeff_le {t u : Nat} (h : 2 * (u + 1) ≤ t + 1) :
    choose t u ≤ choose t (u + 1) := by
  have hs := slope_nonneg h
  simp only [slope, prev] at hs
  omega

/-- Coefficient of x^k in x^f(1+x)^t, including below the shift. -/
def shiftedChoose (f t k : Nat) : Nat := if f ≤ k then choose t (k - f) else 0

/-- Fixed choices and available free choices in the two centre states. -/
structure CubeClass where
  fixed : Nat
  free : Nat
  freeIfCenter : Nat

def CubeClass.capacity (c : CubeClass) : Nat := 2 * c.fixed + c.free

def CubeClass.coeff (c : CubeClass) (center : Bool) (k : Nat) : Nat :=
  shiftedChoose c.fixed c.free k +
    if center then shiftedChoose (c.fixed + 1) c.freeIfCenter k else 0

theorem cubeClass_step (c : CubeClass) (center : Bool) (k : Nat)
    (h : 2 * k + 2 ≤ c.capacity) : c.coeff center k ≤ c.coeff center (k + 1) := by
  have hc : 2 * k + 2 ≤ 2 * c.fixed + c.free := h
  by_cases hk : k < c.fixed
  · have hnot : ¬ c.fixed ≤ k := by omega
    have hnot' : ¬ c.fixed + 1 ≤ k := by omega
    cases center <;> simp [CubeClass.coeff, shiftedChoose, hnot, hnot']
  · have hf : c.fixed ≤ k := by omega
    have hf' : c.fixed ≤ k + 1 := by omega
    have e1 : k + 1 - c.fixed = (k - c.fixed) + 1 := by omega
    cases center with
    | false =>
      simpa [CubeClass.coeff, shiftedChoose, hf, hf', e1] using
        (cube_coeff_le (t := c.free) (u := k - c.fixed) (by omega))
    | true =>
      by_cases he : k = c.fixed
      · subst k
        have hn : ¬ c.fixed + 1 ≤ c.fixed := by omega
        simp [CubeClass.coeff, shiftedChoose, hn, e1]
      · have hb : c.fixed + 1 ≤ k := by omega
        have hb' : c.fixed + 1 ≤ k + 1 := by omega
        have e2 : k + 1 - (c.fixed + 1) = k - c.fixed := by omega
        have e3 : k - (c.fixed + 1) = k - c.fixed - 1 := by omega
        simpa [CubeClass.coeff, shiftedChoose, hf, hf', hb, hb', e1, e2, e3] using
          (augmented_cube_coeff_le (t := c.free) (b := c.freeIfCenter) (u := k - c.fixed)
            (by omega) (by omega))

def classesCoeff (cs : List CubeClass) (center : Bool) (k : Nat) : Nat :=
  (cs.map (fun c => c.coeff center k)).sum

theorem classes_step {cs : List CubeClass} {center : Bool} {k B : Nat}
    (h : 2 * k + 2 ≤ B) (hcap : ∀ c ∈ cs, B ≤ c.capacity) :
    classesCoeff cs center k ≤ classesCoeff cs center (k + 1) := by
  induction cs with
  | nil => simp [classesCoeff]
  | cons c cs ih =>
    have h1 := cubeClass_step c center k (Nat.le_trans h (hcap c (by simp)))
    have h2 := ih (fun d hd => hcap d (by simp [hd]))
    exact Nat.add_le_add h1 h2

/-- An empty path has one class. -/
def CubeClass.empty : CubeClass := ⟨0, 0, 0⟩

/-- Add a free first vertex; if marked, it is blocked by the centre. -/
def CubeClass.addFree (marked : Bool) (c : CubeClass) : CubeClass :=
  ⟨c.fixed, c.free + 1, c.freeIfCenter + (if marked then 0 else 1)⟩

def CubeClass.addFixed (c : CubeClass) : CubeClass :=
  ⟨c.fixed + 1, c.free, c.freeIfCenter⟩

/-- Split on selection of the second point. Only the original first
    point can be marked as a centre neighbour. -/
def pathClasses (marked : Bool) (n : Nat) : List CubeClass :=
  match n with
  | 0 => [CubeClass.empty]
  | 1 => [CubeClass.empty.addFree marked]
  | 2 => [CubeClass.empty.addFree marked, CubeClass.empty.addFixed]
  | n + 3 =>
    (pathClasses false (n + 1)).map (CubeClass.addFree marked) ++
      (pathClasses false n).map CubeClass.addFixed
termination_by n
decreasing_by all_goals omega

theorem pathClasses_capacity (marked : Bool) (n : Nat) {c : CubeClass}
    (hc : c ∈ pathClasses marked n) : (n + 1) / 2 ≤ c.capacity := by
  match n with
  | 0 => omega
  | 1 =>
    rw [pathClasses] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    cases marked <;> decide
  | 2 =>
    rw [pathClasses] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> cases marked <;> decide
  | n + 3 =>
    rw [pathClasses, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      have hh := pathClasses_capacity false (n + 1) hd
      simp only [CubeClass.capacity, CubeClass.addFree] at *
      omega
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      have hh := pathClasses_capacity false n hd
      simp only [CubeClass.capacity, CubeClass.addFixed] at *
      omega
termination_by n
decreasing_by all_goals omega

/-- Independent components contribute disjoint sets of fixed and free sites. -/
def CubeClass.plus (a b : CubeClass) : CubeClass :=
  ⟨a.fixed + b.fixed, a.free + b.free, a.freeIfCenter + b.freeIfCenter⟩

/-- All combinations of path classes in a forest, where each original
    first point is adjacent to the optional centre. Class descriptors can
    recur; their multiplicities are retained. -/
def forestClasses : List Nat → List CubeClass
  | [] => [CubeClass.empty]
  | n :: ns => (pathClasses true n).flatMap (fun a =>
      (forestClasses ns).map (fun b => a.plus b))

def forestCapacity (ns : List Nat) : Nat := (ns.map (fun n => (n + 1) / 2)).sum

theorem forestClasses_capacity {ns : List Nat} {c : CubeClass}
    (hc : c ∈ forestClasses ns) : forestCapacity ns ≤ c.capacity := by
  induction ns generalizing c with
  | nil =>
    simp [forestCapacity]
  | cons n ns ih =>
    rw [forestClasses, List.mem_flatMap] at hc
    obtain ⟨a, ha, hc⟩ := hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have h1 := pathClasses_capacity true n ha
    have h2 := ih hb
    simp only [forestCapacity, List.map_cons, List.sum_cons, CubeClass.capacity, CubeClass.plus] at *
    omega

theorem forestClasses_step {ns : List Nat} {center : Bool} {k : Nat}
    (h : 2 * k + 2 ≤ forestCapacity ns) :
    classesCoeff (forestClasses ns) center k ≤ classesCoeff (forestClasses ns) center (k + 1) :=
  classes_step h (fun _ hc => forestClasses_capacity hc)

#print axioms forestClasses_step

#print axioms classes_step

/-- Coefficient shift by one. -/
def shiftCoeff (p : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => p k

theorem shiftedChoose_shift (f t k : Nat) :
    shiftedChoose (f + 1) t k = shiftCoeff (shiftedChoose f t) k := by
  cases k with
  | zero => simp [shiftedChoose, shiftCoeff]
  | succ k =>
    have h : f + 1 ≤ k + 1 ↔ f ≤ k := by omega
    have e : k + 1 - (f + 1) = k - f := by omega
    simp [shiftedChoose, shiftCoeff, h, e]

theorem shiftedChoose_pascal (f t k : Nat) :
    shiftedChoose f (t + 1) k = shiftedChoose f t k + shiftedChoose (f + 1) t k := by
  by_cases hk : f ≤ k
  · by_cases hf : k = f
    · subst k
      have hn : ¬ f + 1 ≤ f := by omega
      simp [shiftedChoose, hn]
    · have h1 : f + 1 ≤ k := by omega
      have e : k - f = (k - (f + 1)) + 1 := by omega
      simp only [shiftedChoose, if_pos hk, if_pos h1]
      rw [e, choose_pascal]
      omega
  · have h1 : ¬ f + 1 ≤ k := by omega
    simp [shiftedChoose, hk, h1]

def CubeClass.stateCoeff (c : CubeClass) (center : Bool) (k : Nat) : Nat :=
  shiftedChoose c.fixed (if center then c.freeIfCenter else c.free) k

private theorem fixed_stateCoeff (c : CubeClass) (center : Bool) (k : Nat) :
    c.addFixed.stateCoeff center k = shiftCoeff (c.stateCoeff center) k :=
  shiftedChoose_shift _ _ _

private theorem free_stateCoeff (marked : Bool) (c : CubeClass) (center : Bool) (k : Nat) :
    (c.addFree marked).stateCoeff center k =
      c.stateCoeff center k + if center && marked then 0 else shiftCoeff (c.stateCoeff center) k := by
  cases center <;> cases marked <;>
    simp [CubeClass.stateCoeff, CubeClass.addFree, shiftedChoose_pascal, shiftedChoose_shift] <;> rfl

def classesStateCoeff (cs : List CubeClass) (center : Bool) (k : Nat) : Nat :=
  (cs.map (fun c => c.stateCoeff center k)).sum

private theorem sumMap_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

private theorem sumMap_shift (cs : List CubeClass) (center : Bool) (k : Nat) :
    (cs.map (fun c => shiftCoeff (c.stateCoeff center) k)).sum =
      shiftCoeff (classesStateCoeff cs center) k := by
  cases k with
  | zero => induction cs with
    | nil => rfl
    | cons c cs ih => simpa [shiftCoeff] using ih
  | succ k => rfl

theorem classesStateCoeff_fixed (cs : List CubeClass) (center : Bool) (k : Nat) :
    classesStateCoeff (cs.map CubeClass.addFixed) center k =
      shiftCoeff (classesStateCoeff cs center) k := by
  rw [classesStateCoeff, List.map_map]
  simp only [Function.comp_def, fixed_stateCoeff, sumMap_shift]

theorem classesStateCoeff_free (cs : List CubeClass) (marked center : Bool) (k : Nat) :
    classesStateCoeff (cs.map (CubeClass.addFree marked)) center k =
      classesStateCoeff cs center k +
        if center && marked then 0 else shiftCoeff (classesStateCoeff cs center) k := by
  rw [classesStateCoeff, List.map_map]
  cases hx : center && marked
  · simp only [Function.comp_def, free_stateCoeff, hx, Bool.false_eq_true, if_false, sumMap_add, sumMap_shift]
    rfl
  · simp only [Function.comp_def, free_stateCoeff, hx, if_true, Nat.add_zero]
    rfl

theorem classesCoeff_eq_states (cs : List CubeClass) (center : Bool) (k : Nat) :
    classesCoeff cs center k = classesStateCoeff cs false k +
      if center then shiftCoeff (classesStateCoeff cs true) k else 0 := by
  unfold classesCoeff
  cases center
  · simp [CubeClass.coeff, classesStateCoeff, CubeClass.stateCoeff]
  · have he (c : CubeClass) :
        c.coeff true k = c.stateCoeff false k + shiftCoeff (c.stateCoeff true) k := by
      simp [CubeClass.coeff, CubeClass.stateCoeff, shiftedChoose_shift] <;> rfl
    simp only [he, sumMap_add, sumMap_shift, if_true, classesStateCoeff]

/-- Independently of class capacities, count the two path branches by rank:
    the second bit is zero (free first bit unless banned), or one (requires
    both adjacent bits to be zero). -/
def splitPathCoeff (ban : Bool) (n k : Nat) : Nat :=
  match n with
  | 0 => shiftedChoose 0 0 k
  | 1 => shiftedChoose 0 (if ban then 0 else 1) k
  | 2 => shiftedChoose 0 (if ban then 0 else 1) k + shiftedChoose 1 0 k
  | n + 3 =>
    splitPathCoeff false (n + 1) k +
      (if ban then 0 else shiftCoeff (splitPathCoeff false (n + 1)) k) +
      shiftCoeff (splitPathCoeff false n) k
termination_by n
decreasing_by all_goals omega

private theorem sum_append (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, Nat.add_assoc]

theorem pathClasses_eq_splitPathCoeff (marked center : Bool) (n k : Nat) :
    classesStateCoeff (pathClasses marked n) center k =
      splitPathCoeff (center && marked) n k := by
  match n with
  | 0 =>
    rw [pathClasses, splitPathCoeff]
    cases center <;> simp [classesStateCoeff, CubeClass.stateCoeff, CubeClass.empty]
  | 1 =>
    rw [pathClasses, splitPathCoeff]
    cases center <;> cases marked <;>
      simp [classesStateCoeff, CubeClass.stateCoeff, CubeClass.empty, CubeClass.addFree]
  | 2 =>
    rw [pathClasses, splitPathCoeff]
    cases center <;> cases marked <;>
      simp [classesStateCoeff, CubeClass.stateCoeff, CubeClass.empty, CubeClass.addFree, CubeClass.addFixed]
  | n + 3 =>
    rw [pathClasses, splitPathCoeff]
    change (List.map _ (_ ++ _)).sum = _
    rw [List.map_append, sum_append]
    change classesStateCoeff (((pathClasses false (n + 1)).map (CubeClass.addFree marked))) center k +
      classesStateCoeff ((pathClasses false n).map CubeClass.addFixed) center k = _
    rw [classesStateCoeff_free, classesStateCoeff_fixed]
    have h1 : classesStateCoeff (pathClasses false (n + 1)) center =
        splitPathCoeff false (n + 1) := by
      funext j
      simpa using pathClasses_eq_splitPathCoeff false center (n + 1) j
    have h2 : classesStateCoeff (pathClasses false n) center = splitPathCoeff false n := by
      funext j
      simpa using pathClasses_eq_splitPathCoeff false center n j
    rw [h1, h2]
termination_by n
decreasing_by all_goals omega

#print axioms pathClasses_eq_splitPathCoeff

/-- Pair the choices from independent components. -/
def joinClasses (as bs : List CubeClass) : List CubeClass :=
  as.flatMap (fun a => bs.map fun b => a.plus b)

@[simp] theorem CubeClass.empty_plus (c : CubeClass) : CubeClass.empty.plus c = c := by
  cases c <;> simp [CubeClass.empty, CubeClass.plus]

private theorem CubeClass.addFree_plus (marked : Bool) (a b : CubeClass) :
    (a.addFree marked).plus b = (a.plus b).addFree marked := by
  cases a <;> cases b <;> simp [CubeClass.addFree, CubeClass.plus] <;> omega

private theorem CubeClass.addFixed_plus (a b : CubeClass) :
    a.addFixed.plus b = (a.plus b).addFixed := by
  cases a <;> cases b <;> simp [CubeClass.addFixed, CubeClass.plus] <;> omega

@[simp] theorem joinClasses_empty (bs : List CubeClass) :
    joinClasses [CubeClass.empty] bs = bs := by
  simp [joinClasses]

theorem joinClasses_append (as bs cs : List CubeClass) :
    joinClasses (as ++ bs) cs = joinClasses as cs ++ joinClasses bs cs := by
  simp [joinClasses]

theorem joinClasses_free (as bs : List CubeClass) (marked : Bool) :
    joinClasses (as.map (CubeClass.addFree marked)) bs =
      (joinClasses as bs).map (CubeClass.addFree marked) := by
  simp [joinClasses, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, CubeClass.addFree_plus]

theorem joinClasses_fixed (as bs : List CubeClass) :
    joinClasses (as.map CubeClass.addFixed) bs = (joinClasses as bs).map CubeClass.addFixed := by
  simp [joinClasses, List.flatMap_map, List.map_flatMap, List.map_map,
    Function.comp_def, CubeClass.addFixed_plus]

theorem classesStateCoeff_append (as bs : List CubeClass) (center : Bool) (k : Nat) :
    classesStateCoeff (as ++ bs) center k =
      classesStateCoeff as center k + classesStateCoeff bs center k := by
  simp [classesStateCoeff, sum_append]

/-- A marker records whether the current first point is an original head.
    The local splitting recurrence drops the marker when it advances along
    the current path. -/
def markedForestClasses : List (Bool × Nat) → List CubeClass
  | [] => [CubeClass.empty]
  | (marked, n) :: ns => joinClasses (pathClasses marked n) (markedForestClasses ns)

def forestSlots (ns : List (Bool × Nat)) : Nat :=
  (ns.map (fun p => p.2 + 1)).sum

def splitForestCoeff (ns : List (Bool × Nat)) (center : Bool) (k : Nat) : Nat :=
  match ns with
  | [] => shiftedChoose 0 0 k
  | (_, 0) :: ns => splitForestCoeff ns center k
  | (marked, 1) :: ns =>
    splitForestCoeff ns center k +
      if center && marked then 0 else shiftCoeff (splitForestCoeff ns center) k
  | (marked, 2) :: ns =>
    splitForestCoeff ns center k +
      (if center && marked then 0 else shiftCoeff (splitForestCoeff ns center) k) +
      shiftCoeff (splitForestCoeff ns center) k
  | (marked, n + 3) :: ns =>
    splitForestCoeff ((false, n + 1) :: ns) center k +
      (if center && marked then 0
        else shiftCoeff (splitForestCoeff ((false, n + 1) :: ns) center) k) +
      shiftCoeff (splitForestCoeff ((false, n) :: ns) center) k
termination_by forestSlots ns
decreasing_by all_goals simp [forestSlots] <;> omega

theorem markedForestClasses_eq_splitForestCoeff (ns : List (Bool × Nat)) (center : Bool) (k : Nat) :
    classesStateCoeff (markedForestClasses ns) center k = splitForestCoeff ns center k := by
  match ns with
  | [] =>
    rw [markedForestClasses, splitForestCoeff]
    cases center <;> simp [classesStateCoeff, CubeClass.stateCoeff, CubeClass.empty]
  | (marked, 0) :: ns =>
    rw [markedForestClasses, splitForestCoeff, pathClasses, joinClasses_empty]
    exact markedForestClasses_eq_splitForestCoeff ns center k
  | (marked, 1) :: ns =>
    rw [markedForestClasses, splitForestCoeff, pathClasses]
    change classesStateCoeff (joinClasses ([CubeClass.empty].map (CubeClass.addFree marked))
      (markedForestClasses ns)) center k = _
    rw [joinClasses_free, joinClasses_empty, classesStateCoeff_free]
    have h : classesStateCoeff (markedForestClasses ns) center = splitForestCoeff ns center := by
      funext j
      exact markedForestClasses_eq_splitForestCoeff ns center j
    rw [h]
  | (marked, 2) :: ns =>
    rw [markedForestClasses, splitForestCoeff, pathClasses]
    change classesStateCoeff (joinClasses
      ([CubeClass.empty].map (CubeClass.addFree marked) ++ [CubeClass.empty].map CubeClass.addFixed)
      (markedForestClasses ns)) center k = _
    simp only [joinClasses_append, joinClasses_free, joinClasses_fixed, joinClasses_empty,
      classesStateCoeff_append, classesStateCoeff_free, classesStateCoeff_fixed]
    have h : classesStateCoeff (markedForestClasses ns) center = splitForestCoeff ns center := by
      funext j
      exact markedForestClasses_eq_splitForestCoeff ns center j
    rw [h]
  | (marked, n + 3) :: ns =>
    rw [markedForestClasses, splitForestCoeff, pathClasses]
    simp only [joinClasses_append, joinClasses_free, joinClasses_fixed,
      classesStateCoeff_append, classesStateCoeff_free, classesStateCoeff_fixed]
    change classesStateCoeff (markedForestClasses ((false, n + 1) :: ns)) center k +
      (if center && marked then 0 else
        shiftCoeff (classesStateCoeff (markedForestClasses ((false, n + 1) :: ns)) center) k) +
      shiftCoeff (classesStateCoeff (markedForestClasses ((false, n) :: ns)) center) k = _
    have h1 : classesStateCoeff (markedForestClasses ((false, n + 1) :: ns)) center =
        splitForestCoeff ((false, n + 1) :: ns) center := by
      funext j
      exact markedForestClasses_eq_splitForestCoeff ((false, n + 1) :: ns) center j
    have h2 : classesStateCoeff (markedForestClasses ((false, n) :: ns)) center =
        splitForestCoeff ((false, n) :: ns) center := by
      funext j
      exact markedForestClasses_eq_splitForestCoeff ((false, n) :: ns) center j
    rw [h1, h2]
termination_by forestSlots ns
decreasing_by all_goals simp [forestSlots] <;> omega

theorem forestClasses_as_marked (ns : List Nat) :
    forestClasses ns = markedForestClasses (ns.map fun n => (true, n)) := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp only [forestClasses, List.map_cons, markedForestClasses, joinClasses, ← ih]

def optionalCenterCoeff (ns : List Nat) (center : Bool) (k : Nat) : Nat :=
  let ms := ns.map fun n => (true, n)
  splitForestCoeff ms false k + if center then shiftCoeff (splitForestCoeff ms true) k else 0

theorem forestClasses_exact (ns : List Nat) (center : Bool) (k : Nat) :
    classesCoeff (forestClasses ns) center k = optionalCenterCoeff ns center k := by
  rw [forestClasses_as_marked, classesCoeff_eq_states]
  unfold optionalCenterCoeff
  rw [markedForestClasses_eq_splitForestCoeff]
  have h : classesStateCoeff (markedForestClasses (ns.map fun n => (true, n))) true =
      splitForestCoeff (ns.map fun n => (true, n)) true := by
    funext j
    exact markedForestClasses_eq_splitForestCoeff _ _ _
  rw [h]

theorem optionalCenterCoeff_step {ns : List Nat} {center : Bool} {k : Nat}
    (h : 2 * k + 2 ≤ forestCapacity ns) :
    optionalCenterCoeff ns center k ≤ optionalCenterCoeff ns center (k + 1) := by
  rw [← forestClasses_exact, ← forestClasses_exact]
  exact forestClasses_step h

#print axioms optionalCenterCoeff_step

#print axioms augmented_cube_coeff_le

end General.Binomial

