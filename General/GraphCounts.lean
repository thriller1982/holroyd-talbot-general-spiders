module

/- SPDX-License-Identifier: MIT -/
public import General.Model
public import General.PathFacts

@[expose] public section

namespace General.GraphCounts

open PairSeat PathFacts

def cut : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def first : Bool → Nat
  | false => 0
  | true => 1

def lo (on : Bool) (left : Option Bool) : Nat := first on + cut left

def hi (n : Nat) (right : Option Bool) : Nat := n - cut right

def width (n : Nat) (on : Bool) (left right : Option Bool) : Nat :=
  hi n right - lo on left

theorem width_on (n : Nat) (left right : Option Bool) :
    width n true left right = width n false left right - 1 := by
  simp only [width, lo, first, Nat.zero_add]
  omega

def InInterval (n : Nat) (on : Bool) (left right : Option Bool) (k : Fin n) : Prop :=
  lo on left ≤ k.val ∧ k.val < hi n right

def Fixed (on : Bool) (left right : Option Bool) {n : Nat} (k : Fin n) : Prop :=
  (left = some true ∧ k.val = first on) ∨ (right = some true ∧ k.val = n - 1)

def Compatible (n : Nat) (on : Bool) (left right : Option Bool) : Prop :=
  (right = some true → first on ≤ n - 1) ∧
  (left = some true → right = some true → first on + 2 ≤ n - 1)

def Requirements (on : Bool) (left right : Option Bool) {n : Nat} (A : Fin n → Prop) : Prop :=
  (∀ k, A k → first on ≤ k.val) ∧
  (∀ k, k.val = first on → (left = some true → A k) ∧ (left = some false → ¬ A k)) ∧
  (∀ k, k.val = n - 1 → (right = some true → A k) ∧ (right = some false → ¬ A k))

def position {n : Nat} (on : Bool) (left right : Option Bool)
    (j : Fin (width n on left right)) : Fin n :=
  ⟨lo on left + j.val, by
    have hj := j.isLt
    unfold width hi at hj
    omega⟩

theorem position_range {n : Nat} (on : Bool) (left right : Option Bool)
    (j : Fin (width n on left right)) : InInterval n on left right (position on left right j) := by
  have hj := j.isLt
  unfold width at hj
  change lo on left ≤ lo on left + j.val ∧ lo on left + j.val < hi n right
  omega

theorem position_inv {n : Nat} {on : Bool} {left right : Option Bool} {k : Fin n}
    (hk : InInterval n on left right k) :
    ∃ j : Fin (width n on left right), position on left right j = k := by
  unfold InInterval at hk
  let j : Fin (width n on left right) := ⟨k.val - lo on left, by
    unfold width
    omega⟩
  refine ⟨j, Fin.ext ?_⟩
  change lo on left + (k.val - lo on left) = k.val
  omega

theorem position_inj {n : Nat} {on : Bool} {left right : Option Bool}
    {i j : Fin (width n on left right)} (h : position on left right i = position on left right j) :
    i = j := by
  have he := congrArg Fin.val h
  change lo on left + i.val = lo on left + j.val at he
  exact Fin.ext (by omega)

theorem position_close {n : Nat} (on : Bool) (left right : Option Bool)
    (i j : Fin (width n on left right)) :
    closePath (position on left right i) (position on left right j) ↔ closePath i j := by
  change (_ + i.val ≤ _ + j.val + 1 ∧ _ + j.val ≤ _ + i.val + 1) ↔
    (i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1)
  omega

private theorem fixed_not_close_interval {n : Nat} {on : Bool} {left right : Option Bool}
    {i j : Fin n} (hF : Fixed on left right i) (hI : InInterval n on left right j) :
    ¬ closePath i j := by
  rcases hF with ⟨hl, hk⟩ | ⟨hr, hk⟩
  · subst left
    simp only [InInterval, lo, cut] at hI
    unfold closePath
    omega
  · subst right
    simp only [InInterval, hi, cut] at hI
    unfold closePath
    omega

private theorem close_symm {n : Nat} {i j : Fin n} : closePath i j ↔ closePath j i :=
  and_comm

private theorem fixed_independent {n : Nat} {on : Bool} {left right : Option Bool}
    (h : Compatible n on left right) :
    PathIndependent (Fixed (n := n) on left right) := by
  intro i j fi fj hc
  apply Fin.ext
  unfold closePath at hc
  rcases fi with ⟨hl, hi⟩ | ⟨hr, hi⟩ <;> rcases fj with ⟨hl', hj⟩ | ⟨hr', hj⟩
  · omega
  · have := h.2 hl hr'; omega
  · have := h.2 hl' hr; omega
  · omega

private theorem compatible_of_real {n : Nat} {on : Bool} {left right : Option Bool}
    {A : Fin n → Prop} (hn : 0 < n) (hl : left ≠ none → 3 ≤ n)
    (hI : PathIndependent A) (hR : Requirements on left right A) :
    Compatible n on left right := by
  have hleft : first on ≤ 1 := by cases on <;> decide
  constructor
  · intro hr
    let j : Fin n := ⟨n - 1, by omega⟩
    exact hR.1 _ ((hR.2.2 j rfl).1 hr)
  · intro hlt hrt
    have hlen := hl (by simp [hlt])
    let i : Fin n := ⟨first on, by omega⟩
    let j : Fin n := ⟨n - 1, by omega⟩
    have ha : A i := (hR.2.1 i rfl).1 hlt
    have hb : A j := (hR.2.2 j rfl).1 hrt
    apply Classical.byContradiction
    intro hbad
    have hc : closePath i j := by unfold closePath; dsimp [i,j]; omega
    have hval := congrArg Fin.val (hI i j ha hb hc)
    dsimp [i,j] at hval
    omega

theorem requires_interval_or_fixed {n : Nat} {on : Bool} {left right : Option Bool}
    {A : Fin n → Prop} (hn : 0 < n) (hl : left ≠ none → 3 ≤ n)
    (hI : PathIndependent A) (hR : Requirements on left right A)
    {k : Fin n} (hk : A k) : Fixed on left right k ∨ InInterval n on left right k := by
  have hks := hR.1 k hk
  have hklt := k.isLt
  have hb : first on ≤ 1 := by cases on <;> decide
  by_cases hfix : Fixed on left right k
  · exact Or.inl hfix
  apply Or.inr
  constructor
  · unfold lo
    cases left with
    | none => simpa [cut] using hks
    | some b =>
      have hn3 := hl (by simp)
      cases b
      · change first on + 1 ≤ k.val
        by_cases he : k.val = first on
        · exact ((hR.2.1 k he).2 rfl hk).elim
        · omega
      · change first on + 2 ≤ k.val
        by_cases he : k.val = first on
        · exact (hfix (Or.inl ⟨rfl, he⟩)).elim
        by_cases he' : k.val = first on + 1
        · let i : Fin n := ⟨first on, by omega⟩
          have ha : A i := (hR.2.1 i rfl).1 rfl
          have hc : closePath i k := by unfold closePath; dsimp [i]; omega
          have hv := congrArg Fin.val (hI i k ha hk hc)
          dsimp [i] at hv
          omega
        · omega
  · unfold hi
    cases right with
    | none => simp [cut]
    | some b =>
      cases b
      · change k.val < n - 1
        by_cases he : k.val = n - 1
        · exact ((hR.2.2 k he).2 rfl hk).elim
        · omega
      · change k.val < n - 2
        by_cases he : k.val = n - 1
        · exact (hfix (Or.inr ⟨rfl, he⟩)).elim
        by_cases he' : k.val + 1 = n - 1
        · let i : Fin n := ⟨n - 1, by omega⟩
          have ha : A i := (hR.2.2 i rfl).1 rfl
          have hc : closePath i k := by unfold closePath; dsimp [i]; omega
          have hv := congrArg Fin.val (hI i k ha hk hc)
          dsimp [i] at hv
          omega
        · omega

def restrict {n : Nat} (on : Bool) (left right : Option Bool)
    (A : Fin n → Prop) (j : Fin (width n on left right)) : Prop :=
  A (position on left right j)

def extend {n : Nat} (on : Bool) (left right : Option Bool)
    (B : Fin (width n on left right) → Prop) (k : Fin n) : Prop :=
  Fixed on left right k ∨ ∃ j, B j ∧ position on left right j = k

theorem restrict_independent {n : Nat} (on : Bool) (left right : Option Bool)
    {A : Fin n → Prop} (h : PathIndependent A) :
    PathIndependent (restrict on left right A) := by
  intro u v hu hv hc
  exact position_inj (h _ _ hu hv ((position_close on left right u v).mpr hc))

theorem extend_independent {n : Nat} {on : Bool} {left right : Option Bool}
    (hC : Compatible n on left right) {B : Fin (width n on left right) → Prop}
    (h : PathIndependent B) : PathIndependent (extend on left right B) := by
  intro u v hu hv hc
  rcases hu with hu | ⟨i, hi, rfl⟩ <;> rcases hv with hv | ⟨j, hj, rfl⟩
  · exact fixed_independent hC _ _ hu hv hc
  · exact (fixed_not_close_interval hu (position_range on left right j) hc).elim
  · exact (fixed_not_close_interval hv (position_range on left right i) (close_symm.mp hc)).elim
  · exact congrArg (position on left right) (h i j hi hj ((position_close on left right i j).mp hc))

theorem extend_requirements {n : Nat} {on : Bool} {left right : Option Bool}
    (hl : left ≠ none → 3 ≤ n) (hC : Compatible n on left right)
    (B : Fin (width n on left right) → Prop) : Requirements on left right (extend on left right B) := by
  have hb : first on ≤ 1 := by cases on <;> decide
  have hlo : first on ≤ lo on left := by unfold lo; omega
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rcases hk with hf | ⟨j, _, rfl⟩
    · rcases hf with ⟨_, he⟩ | ⟨hr, he⟩
      · omega
      · rw [he]
        exact hC.1 hr
    · change first on ≤ lo on left + j.val
      omega
  · intro k he
    refine ⟨fun ht => Or.inl (Or.inl ⟨ht, he⟩), ?_⟩
    intro hf h
    have hn3 := hl (by simp [hf])
    rcases h with h | ⟨j, _, rfl⟩
    · rcases h with ⟨ht, _⟩ | ⟨_, hk⟩
      · simp [hf] at ht
      · omega
    · change lo on left + j.val = first on at he
      simp [lo, hf, cut] at he
      omega
  · intro k he
    refine ⟨fun ht => Or.inl (Or.inr ⟨ht, he⟩), ?_⟩
    intro hf h
    rcases h with h | ⟨j, _, rfl⟩
    · rcases h with ⟨ht, hk⟩ | ⟨ht, _⟩
      · have hn3 := hl (by simp [ht])
        omega
      · simp [hf] at ht
    · have hs := (position_range on left right j).2
      unfold hi at hs
      simp [hf, cut] at hs
      omega

theorem restrict_extend {n : Nat} (on : Bool) (left right : Option Bool)
    (B : Fin (width n on left right) → Prop) : restrict on left right (extend on left right B) = B := by
  funext j
  apply propext
  change Fixed on left right (position on left right j) ∨
    (∃ i, B i ∧ position on left right i = position on left right j) ↔ B j
  constructor
  · rintro (hf | ⟨i, hb, hi⟩)
    · apply False.elim
      apply fixed_not_close_interval hf (position_range on left right j)
      unfold closePath
      omega
    · exact position_inj hi ▸ hb
  · intro h
    exact Or.inr ⟨j, h, rfl⟩

theorem extend_restrict {n : Nat} {on : Bool} {left right : Option Bool}
    {A : Fin n → Prop} (hn : 0 < n) (hl : left ≠ none → 3 ≤ n)
    (hI : PathIndependent A) (hR : Requirements on left right A) :
    extend on left right (restrict on left right A) = A := by
  funext k
  apply propext
  constructor
  · rintro (hf | ⟨j, hj, rfl⟩)
    · rcases hf with ⟨hlt, hk⟩ | ⟨hrt, hk⟩
      · exact (hR.2.1 k hk).1 hlt
      · exact (hR.2.2 k hk).1 hrt
    · exact hj
  · intro hk
    rcases requires_interval_or_fixed hn hl hI hR hk with hf | hi
    · exact Or.inl hf
    · obtain ⟨j, rfl⟩ := position_inv hi
      exact Or.inr ⟨j, hk, rfl⟩

/-- Exact, rank-independent correspondence between a valid constrained arm
and the unlabelled interval with its ordinary path edges. -/
theorem valid_arm_iff {n : Nat} {on : Bool} {left right : Option Bool} {A : Fin n → Prop}
    (hn : 0 < n) (hl : left ≠ none → 3 ≤ n) :
    PathIndependent A ∧ Requirements on left right A ↔
    Compatible n on left right ∧ ∃ B, PathIndependent B ∧ extend on left right B = A := by
  constructor
  · rintro ⟨hI, hR⟩
    exact ⟨compatible_of_real hn hl hI hR, restrict on left right A, restrict_independent on left right hI,
      extend_restrict hn hl hI hR⟩
  · rintro ⟨hc, B, hb, he⟩
    rw [← he]
    exact ⟨extend_independent hc hb, extend_requirements hl hc B⟩

private theorem count_disjoint_or {α : Type} (L : List α) (P Q : α → Prop)
    (h : ∀ a ∈ L, ¬ (P a ∧ Q a)) :
    count L (fun a => P a ∨ Q a) = count L P + count L Q := by
  classical
  unfold count
  rw [← total_add]
  apply total_congr_on
  intro a ha
  have hn := h a ha
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [indicator, hp, hq] at *

private theorem fixed_count {n : Nat} {on : Bool} {left right : Option Bool}
    (hn : 0 < n) (hl : left ≠ none → 3 ≤ n) (hC : Compatible n on left right) :
    count (indices n) (Fixed on left right) =
      indicator (left = some true) + indicator (right = some true) := by
  have hb : first on ≤ 1 := by cases on <;> decide
  unfold Fixed
  rw [count_disjoint_or]
  · congr 1
    · by_cases h : left = some true
      · have hn3 := hl (by simp [h])
        let a : Fin n := ⟨first on, by omega⟩
        rw [show count (indices n) (fun k : Fin n => left = some true ∧ k.val = first on) =
          count (indices n) (fun k => k = a) from count_congr (fun k _ => by
            simp only [h, true_and]; exact ⟨fun hk => Fin.ext hk, fun hk => congrArg Fin.val hk⟩)]
        simp [count_once (nodup_indices _) (mem_indices a), indicator, h]
      · simp [h, indicator, count_zero]
    · by_cases h : right = some true
      · let a : Fin n := ⟨n - 1, by omega⟩
        rw [show count (indices n) (fun k : Fin n => right = some true ∧ k.val = n - 1) =
          count (indices n) (fun k => k = a) from count_congr (fun k _ => by
            simp only [h, true_and]; exact ⟨fun hk => Fin.ext hk, fun hk => congrArg Fin.val hk⟩)]
        simp [count_once (nodup_indices _) (mem_indices a), indicator, h]
      · simp [h, indicator, count_zero]
  · intro k _ h
    obtain ⟨⟨hlt, hk⟩, hrt, hq⟩ := h
    have := hC.2 hlt hrt
    omega

/-- Adding the prescribed endpoints increases the exact arm cardinality by
the number of prescribed-taken labels, without any dependence on the centre state. -/
theorem count_extend {n : Nat} {on : Bool} {left right : Option Bool}
    (hn : 0 < n) (hl : left ≠ none → 3 ≤ n) (hC : Compatible n on left right)
    (B : Fin (width n on left right) → Prop) :
    count (indices n) (extend on left right B) =
      indicator (left = some true) + indicator (right = some true) +
        count (indices (width n on left right)) B := by
  classical
  unfold extend
  rw [count_disjoint_or, fixed_count hn hl hC]
  · congr 1
    rw [count_length, count_length]
    let f := position (n := n) on left right
    have hp : (select (indices n) (fun k => ∃ j, B j ∧ f j = k)).Perm
        ((select (indices (width n on left right)) B).map f) := by
      apply perm_of_mem_iff (nodup_select (nodup_indices _) _)
        (nodup_map_on _ (nodup_select (nodup_indices _) _) (fun a _ b _ he => position_inj he))
      intro k
      simp only [List.mem_map, mem_select, mem_indices, true_and, f]
    simpa only [List.length_map] using hp.length_eq
  · intro k _ h
    obtain ⟨hf, j, hj, rfl⟩ := h
    refine fixed_not_close_interval hf (position_range on left right j) ?_
    unfold closePath
    omega

theorem compatible_off {n : Nat} {left right : Option Bool}
    (hl : left ≠ none → 3 ≤ n) : Compatible n false left right := by
  constructor
  · intro _
    exact Nat.zero_le _
  · intro h _
    have := hl (by simp [h])
    simp only [first, Nat.zero_add]
    omega

theorem compatible_on_iff {n : Nat} {left right : Option Bool}
    (hn : 0 < n) (hl : left ≠ none → 3 ≤ n) :
    Compatible n true left right ↔
      ¬ (n = 1 ∧ right = some true) ∧
      ¬ (n = 3 ∧ left = some true ∧ right = some true) := by
  simp only [Compatible, first]
  constructor
  · intro h
    constructor
    · rintro ⟨hl, hr⟩
      have := h.1 hr
      omega
    · rintro ⟨hn, hl, hr⟩
      have := h.2 hl hr
      omega
  · intro h
    constructor
    · intro hr
      have hy : n ≠ 1 := fun e => h.1 ⟨e, hr⟩
      omega
    · intro hlt hrt
      have hh := hl (by simp [hlt])
      have hy : n ≠ 3 := fun e => h.2 ⟨e, hlt, hrt⟩
      omega

variable {m : Nat} {ell : Fin m → Nat}

def ArmChoices (ell : Fin m → Nat) (on : Bool) (left right : Fin m → Option Bool) :=
  (i : Fin m) → Fin (width (ell i) on (left i) (right i)) → Prop

def InFibre (on : Bool) (left right : Fin m → Option Bool) (A : VertexSet ell) : Prop :=
  (Has A .centre ↔ on = true) ∧ Independent A ∧
    ∀ i, Requirements on (left i) (right i) (fun k => Has A (.arm i k))

noncomputable def lift (on : Bool) (left right : Fin m → Option Bool)
    (B : ArmChoices ell on left right) : VertexSet ell :=
  ofPredicate (fun v => match v with
    | .centre => on = true
    | .arm i k => extend on (left i) (right i) (B i) k)

def projectArms (on : Bool) (left right : Fin m → Option Bool) (A : VertexSet ell) :
    ArmChoices ell on left right :=
  fun i => restrict on (left i) (right i) (fun k => Has A (.arm i k))

private theorem lift_centre (on : Bool) (left right : Fin m → Option Bool)
    (B : ArmChoices ell on left right) : Has (lift on left right B) .centre ↔ on = true :=
  ofPredicate_has .. 

private theorem lift_arm (on : Bool) (left right : Fin m → Option Bool)
    (B : ArmChoices ell on left right) (i : Fin m) (k : Fin (ell i)) :
    Has (lift on left right B) (.arm i k) ↔ extend on (left i) (right i) (B i) k :=
  ofPredicate_has ..

theorem lift_fibre {on : Bool} {left right : Fin m → Option Bool}
    (hleft : ∀ i, left i ≠ none → 3 ≤ ell i)
    (hC : ∀ i, Compatible (ell i) on (left i) (right i))
    {B : ArmChoices ell on left right} (hB : ∀ i, PathIndependent (B i)) :
    InFibre on left right (lift on left right B) := by
  have ha (i : Fin m) := extend_requirements (hleft i) (hC i) (B i)
  have hI (i : Fin m) := extend_independent (hC i) (hB i)
  refine ⟨lift_centre .., ?_, ?_⟩
  · intro u v hu hv he
    cases u with
    | centre =>
      cases v with
      | centre => exact he
      | arm i k =>
        have ho := (lift_centre ..).mp hu
        have h := (ha i).1 k ((lift_arm ..).mp hv)
        rw [ho] at h
        change k.val = 0 at he
        simp [first, he] at h
    | arm i k =>
      cases v with
      | centre =>
        have ho := (lift_centre ..).mp hv
        have h := (ha i).1 k ((lift_arm ..).mp hu)
        rw [ho] at h
        change k.val = 0 at he
        simp [first, he] at h
      | arm j t =>
        obtain ⟨he, ht⟩ := he
        subst j
        have h := congrArg Fin.val <| hI i k t ((lift_arm ..).mp hu) ((lift_arm ..).mp hv)
          (by unfold closePath; omega)
        omega
  · intro i
    exact ⟨fun k hk => (ha i).1 k ((lift_arm ..).mp hk),
      fun k hk => ⟨fun h => (lift_arm ..).mpr ((ha i).2.1 k hk |>.1 h),
        fun h h' => (ha i).2.1 k hk |>.2 h ((lift_arm ..).mp h')⟩,
      fun k hk => ⟨fun h => (lift_arm ..).mpr ((ha i).2.2 k hk |>.1 h),
        fun h h' => (ha i).2.2 k hk |>.2 h ((lift_arm ..).mp h')⟩⟩

private theorem each_independent {A : VertexSet ell} (hI : Independent A)
    (i : Fin m) : PathIndependent (fun k => Has A (.arm i k)) := by
  intro u v hu hv hc
  by_cases h : u.val = v.val
  · exact Fin.ext h
  · unfold closePath at hc
    exact (hI hu hv (show Edge (.arm i u) (.arm i v) from ⟨rfl, by omega⟩)).elim

theorem projectArms_independent {on : Bool} {left right : Fin m → Option Bool}
    {A : VertexSet ell} (hI : Independent A) (i : Fin m) :
    PathIndependent (projectArms on left right A i) :=
  restrict_independent _ _ _ (each_independent hI i)

theorem projectArms_lift {on : Bool} {left right : Fin m → Option Bool}
    (B : ArmChoices ell on left right) :
    projectArms on left right (lift on left right B) = B := by
  funext i
  have he : (fun k => Has (lift on left right B) (.arm i k)) =
      extend on (left i) (right i) (B i) := funext (fun k => propext (lift_arm ..))
  change restrict on (left i) (right i) (fun k => Has (lift on left right B) (.arm i k)) = B i
  rw [he, restrict_extend]

theorem lift_projectArms {on : Bool} {left right : Fin m → Option Bool}
    (hl : ∀ i, 0 < ell i) (ht : ∀ i, left i ≠ none → 3 ≤ ell i)
    {A : VertexSet ell} (h : InFibre on left right A) :
    lift on left right (projectArms on left right A) = A := by
  apply vertexSet_ext
  intro v
  cases v with
  | centre => exact (lift_centre ..).trans h.1.symm
  | arm i k =>
    rw [lift_arm]
    change extend on (left i) (right i) (restrict on (left i) (right i)
      (fun a => Has A (.arm i a))) k ↔ Has A (.arm i k)
    rw [extend_restrict (hl i) (ht i) (each_independent h.2.1 i) (h.2.2 i)]

theorem fibre_compatible {on : Bool} {left right : Fin m → Option Bool}
    (hl : ∀ i, 0 < ell i) (ht : ∀ i, left i ≠ none → 3 ≤ ell i)
    {A : VertexSet ell} (h : InFibre on left right A) (i : Fin m) :
    Compatible (ell i) on (left i) (right i) :=
  compatible_of_real (hl i) (ht i) (each_independent h.2.1 i) (h.2.2 i)

noncomputable def chosenCount (left right : Fin m → Option Bool) : Nat :=
  total (indices m) (fun i => indicator (left i = some true) + indicator (right i = some true))

noncomputable def residualCount {on : Bool} {left right : Fin m → Option Bool}
    (B : ArmChoices ell on left right) : Nat :=
  total (indices m) (fun i => count (indices (width (ell i) on (left i) (right i))) (B i))

theorem lift_card {on : Bool} {left right : Fin m → Option Bool}
    (hl : ∀ i, 0 < ell i) (ht : ∀ i, left i ≠ none → 3 ≤ ell i)
    (hC : ∀ i, Compatible (ell i) on (left i) (right i))
    (B : ArmChoices ell on left right) :
    card (lift on left right B) = first on + chosenCount left right + residualCount B := by
  rw [card_arm_split, indicator_congr (lift_centre ..)]
  have he : indicator (on = true) = first on := by cases on <;> simp [indicator, first]
  rw [he]
  have htot : total (indices m)
      (fun i => count (indices (ell i)) (fun k => Has (lift on left right B) (.arm i k))) =
      total (indices m) (fun i => (indicator (left i = some true) + indicator (right i = some true)) +
        count (indices (width (ell i) on (left i) (right i))) (B i)) := by
    apply total_congr_on
    intro i _
    have hh := count_congr (xs := indices (ell i)) (fun k _ => lift_arm on left right B i k)
    rw [hh, count_extend (hl i) (ht i) (hC i)]
  rw [htot, total_add]
  simp only [chosenCount, residualCount, Nat.add_assoc]

/-- Every fixed-centre-state fibre has the claimed disjoint-arm rank, and the
unlabelled pieces are independent paths, filled without loss or multiplicity. -/
theorem rank_fibre_iff {on : Bool} {left right : Fin m → Option Bool}
    (hl : ∀ i, 0 < ell i) (ht : ∀ i, left i ≠ none → 3 ≤ ell i)
    {A : VertexSet ell} {r : Nat} :
    (InFibre on left right A ∧ card A = r) ↔
      (∀ i, Compatible (ell i) on (left i) (right i)) ∧
      ∃ B : ArmChoices ell on left right,
        (∀ i, PathIndependent (B i)) ∧
        first on + chosenCount left right + residualCount B = r ∧
        lift on left right B = A := by
  constructor
  · rintro ⟨h, rfl⟩
    have hc := fibre_compatible hl ht h
    refine ⟨hc, projectArms on left right A, projectArms_independent h.2.1, ?_,
      lift_projectArms hl ht h⟩
    rw [← lift_card hl ht hc, lift_projectArms hl ht h]
  · rintro ⟨hc, B, hB, hcard, rfl⟩
    exact ⟨lift_fibre ht hc hB, (lift_card hl ht hc B).trans hcard⟩

noncomputable def propWords (n : Nat) : Listing (Fin n → Prop) := by
  classical
  exact (Listing.bool.functions n).image (fun f k => f k = true) (fun f k => decide (f k))
    (by intro a; funext k; cases h : a k <;> simp [h])
    (by intro a; funext k; apply propext; simp)

noncomputable def choicesListing (ell : Fin m → Nat) (on : Bool)
    (left right : Fin m → Option Bool) : Listing (ArmChoices ell on left right) :=
  dependentFunctions (fun i => propWords (width (ell i) on (left i) (right i)))

noncomputable def fixedFibreCount (ell : Fin m → Nat) (on : Bool)
    (left right : Fin m → Option Bool) (r : Nat) : Nat :=
  familyCard (fun A : VertexSet ell => InFibre on left right A ∧ card A = r)

noncomputable def independentPathForestCount (ell : Fin m → Nat) (on : Bool)
    (left right : Fin m → Option Bool) (q : Nat) : Nat :=
  count (choicesListing ell on left right).items
    (fun B => (∀ i, PathIndependent (B i)) ∧ residualCount B = q)

attribute [local instance] Classical.propDecidable in
theorem fixedFibreCount_exact {on : Bool} {left right : Fin m → Option Bool}
    (hl : ∀ i, 0 < ell i) (ht : ∀ i, left i ≠ none → 3 ≤ ell i) (r : Nat) :
    fixedFibreCount ell on left right r = if
      (∀ i, Compatible (ell i) on (left i) (right i)) ∧ first on + chosenCount left right ≤ r
      then independentPathForestCount ell on left right (r - (first on + chosenCount left right))
      else 0 := by
  classical
  by_cases hc : ∀ i, Compatible (ell i) on (left i) (right i)
  · by_cases hr : first on + chosenCount left right ≤ r
    · rw [if_pos ⟨hc, hr⟩]
      unfold fixedFibreCount familyCard independentPathForestCount
      rw [count_length, count_length]
      let T := select (vertexSets ell).items (fun A => InFibre on left right A ∧ card A = r)
      let S := select (choicesListing ell on left right).items
        (fun B => (∀ i, PathIndependent (B i)) ∧ residualCount B = r - (first on + chosenCount left right))
      have hInjective (B C : ArmChoices ell on left right)
          (he : lift on left right B = lift on left right C) : B = C := by
        have hg := congrArg (projectArms on left right) he
        simpa only [projectArms_lift] using hg
      have hp : (S.map (lift on left right)).Perm T := by
        apply perm_of_mem_iff
          (nodup_map_on _ (nodup_select (choicesListing ell on left right).nodup _)
            (fun B _ C _ he => hInjective B C he))
          (nodup_select (vertexSets ell).nodup _)
        intro A
        simp only [S, T, List.mem_map, mem_select, Listing.full, true_and]
        rw [rank_fibre_iff hl ht]
        constructor
        · rintro ⟨B, ⟨hi, hq⟩, hB⟩
          exact ⟨hc, B, hi, by omega, hB⟩
        · rintro ⟨_, B, hi, hq, hB⟩
          exact ⟨B, ⟨hi, by omega⟩, hB⟩
      simpa only [S, T, List.length_map] using hp.length_eq.symm
    · rw [if_neg (fun h => hr h.2)]
      unfold fixedFibreCount familyCard
      apply count_zero
      intro A _ hA
      obtain ⟨_, B, _, hB, _⟩ := (rank_fibre_iff hl ht).mp hA
      omega
  · rw [if_neg (fun h => hc h.1)]
    unfold fixedFibreCount familyCard
    apply count_zero
    intro A _ hA
    exact hc (fun i => fibre_compatible hl ht hA.1 i)

#print axioms fixedFibreCount_exact

/-- Count a disjoint path forest directly from its vector of path lengths. -/
noncomputable def forestCard (widths : Fin m → Nat) (q : Nat) : Nat :=
  count (dependentFunctions (fun i => propWords (widths i))).items
    (fun B => (∀ i, PathIndependent (B i)) ∧
      total (indices m) (fun i => count (indices (widths i)) (B i)) = q)

theorem independentPathForestCount_eq_forestCard (ell : Fin m → Nat) (on : Bool)
    (left right : Fin m → Option Bool) (q : Nat) :
    independentPathForestCount ell on left right q =
      forestCard (fun i => width (ell i) on (left i) (right i)) q := rfl

theorem fixedFibreCount_congr {on : Bool}
    {left right l' r' : Fin m → Option Bool}
    (hl : ∀ i, 0 < ell i) (ha : ∀ i, left i ≠ none → 3 ≤ ell i)
    (hb : ∀ i, l' i ≠ none → 3 ≤ ell i)
    (hC : (∀ i, Compatible (ell i) on (left i) (right i)) ↔
      (∀ i, Compatible (ell i) on (l' i) (r' i)))
    (hw : ∀ i, width (ell i) on (left i) (right i) = width (ell i) on (l' i) (r' i))
    (hCount : chosenCount left right = chosenCount l' r')
    (r : Nat) :
    fixedFibreCount ell on left right r = fixedFibreCount ell on l' r' r := by
  classical
  rw [fixedFibreCount_exact hl ha, fixedFibreCount_exact hl hb,
    independentPathForestCount_eq_forestCard, independentPathForestCount_eq_forestCard,
    funext hw, hCount]
  by_cases h : ∀ i, Compatible (ell i) on (left i) (right i)
  · simp [h, hC.mp h]
  · have hn : ¬ ∀ i, Compatible (ell i) on (l' i) (r' i) := fun q => h (hC.mpr q)
    simp [h, hn]

private theorem width_swap (n : Nat) (on : Bool) (l r : Option Bool) :
    width n on l r = width n on r l := by
  unfold width lo hi
  omega

private theorem compatible_swap {n : Nat} {on : Bool} (h : 3 ≤ n) (l r : Option Bool) :
    Compatible n on l r ↔ Compatible n on r l := by
  have hb : first on ≤ 1 := by cases on <;> decide
  refine ⟨fun hC => ⟨fun _ => by omega, fun hr hl => hC.2 hl hr⟩,
    fun hC => ⟨fun _ => by omega, fun hl hr => hC.2 hr hl⟩⟩

def replaceArm (f : Fin m → Option Bool) (i : Fin m) (val : Option Bool) (j : Fin m) :
    Option Bool := if j = i then val else f j

/-- In a long arm both boundary conditions can be exchanged, without changing
the fibre cardinality in either state of the centre. -/
theorem fixedFibreCount_swap_endpoints {on : Bool} {left right : Fin m → Option Bool}
    (hl : ∀ i, 0 < ell i) (ha : ∀ i, left i ≠ none → 3 ≤ ell i)
    (j : Fin m) (hj : 3 ≤ ell j) (r : Nat) :
    fixedFibreCount ell on left right r =
      fixedFibreCount ell on (replaceArm left j (right j)) (replaceArm right j (left j)) r := by
  apply fixedFibreCount_congr hl ha
  · intro i
    by_cases h : i = j
    · subst i; intro _; exact hj
    · simpa [replaceArm, h] using ha i
  · constructor <;> intro H i <;> by_cases he : i = j
    · subst i
      simpa [replaceArm] using (compatible_swap hj (left j) (right j)).mp (H j)
    · simpa only [replaceArm, if_neg he] using H i
    · subst i
      apply (compatible_swap hj (left j) (right j)).mpr
      simpa [replaceArm] using H j
    · simpa only [replaceArm, if_neg he] using H i
  · intro i
    by_cases h : i = j
    · subst i; simpa [replaceArm] using width_swap (ell j) on (left j) (right j)
    · simp [replaceArm, h]
  · unfold chosenCount
    apply total_congr_on
    intro i _
    by_cases h : i = j
    · subst i; simp [replaceArm, Nat.add_comm]
    · simp [replaceArm, h]

end General.GraphCounts





