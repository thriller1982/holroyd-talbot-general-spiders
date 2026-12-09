module

/- SPDX-License-Identifier: MIT -/
public import General.GraphCounts
public import General.Projection

@[expose] public section

namespace General.EndpointLabels

open PairSeat GraphCounts Projection

variable {m : Nat} {ell : Fin m → Nat}

def firstLabel (i : Fin m) (hi : 3 ≤ ell i) : Vertex ell :=
  .arm i ⟨0, by omega⟩

def AtEndpoints (mask : VertexSet ell) : Prop :=
  ¬ Has mask .centre ∧ ∀ (i : Fin m) (k : Fin (ell i)),
    Has mask (.arm i k) → (k.val = 0 ∧ 3 ≤ ell i) ∨ k.val = ell i - 1

def choice (mask Q : VertexSet ell) (v : Vertex ell) : Option Bool :=
  if mask v then some (Q v) else none

def leftChoice (mask Q : VertexSet ell) (i : Fin m) : Option Bool :=
  if h : 3 ≤ ell i then choice mask Q (firstLabel i h) else none

def rightChoice (hl : ∀ i, 0 < ell i) (mask Q : VertexSet ell) (i : Fin m) : Option Bool :=
  choice mask Q (leaf i (hl i))

theorem choice_spec (mask Q : VertexSet ell) (v : Vertex ell) (p : Prop) :
    ((choice mask Q v = some true → p) ∧ (choice mask Q v = some false → ¬ p)) ↔
      (Has mask v → (Has Q v ↔ p)) := by
  cases hM : mask v <;> cases hQ : Q v <;> simp [choice,Has,hM,hQ]

theorem leftChoice_long {mask Q : VertexSet ell} {i : Fin m} :
    leftChoice mask Q i ≠ none → 3 ≤ ell i := by
  intro h
  by_cases hh : 3 ≤ ell i
  · exact hh
  · exact False.elim (h (by simp [leftChoice, hh]))

theorem visible_first (A : VertexSet ell) (i : Fin m) (h : 3 ≤ ell i)
    (j : Fin (ell i)) (on : Bool) (hc : A .centre = on) (hj : j.val = first on) :
    visible (fun _ => true) A (firstLabel i h) ↔ Has A (.arm i j) := by
  apply visible_iff_decode
  unfold firstLabel
  cases on with
  | false =>
    have he : j.val = 0 := hj
    have hh : j = ⟨0, by omega⟩ := Fin.ext he
    rw [hh]
    simp [decode, h, hc]
  | true =>
    have he : j.val = 1 := hj
    have hh : j = ⟨1, by omega⟩ := Fin.ext he
    rw [hh]
    simp [decode, h, hc]

theorem independent_first {A : VertexSet ell} (ind : Independent A)
    (on : Bool) (hc : A .centre = on) (i : Fin m) (k : Fin (ell i)) :
    Has A (.arm i k) → first on ≤ k.val := by
  intro h
  cases on with
  | false => exact Nat.zero_le _ 
  | true =>
    have hne : k.val ≠ 0 := fun h0 => ind hc h h0
    change 1 ≤ k.val
    omega

/-- At the final endpoint stage, the exact trace in either centre state is
    equivalent to the local left/right endpoint conditions used to count it. -/
theorem fibre_iff_project {A mask Q : VertexSet ell} (hl : ∀ i, 0 < ell i)
    (hm : AtEndpoints mask) (hq : Subset Q mask) (hA : Independent A) (on : Bool)
    (hc : A .centre = on) :
    InFibre on (leftChoice mask Q) (rightChoice hl mask Q) A ↔
      project mask (fun _ => true) A = Q := by
  have hc' : Has A .centre ↔ on = true := by simp [Has, hc]
  constructor
  · intro h
    apply vertexSet_ext
    intro v
    rw [has_project]
    constructor
    · intro hh
      cases v with
      | centre => exact False.elim (hm.1 hh.1)
      | arm i k =>
        rcases hm.2 i k hh.1 with ⟨hk, hlong⟩ | he
        · have hv : Vertex.arm i k = firstLabel i hlong := congrArg (Vertex.arm i) (Fin.ext hk)
          rw [hv] at hh ⊢
          let j : Fin (ell i) := ⟨first on, by cases on <;> simp [first] <;> omega⟩
          have ht := (h.2.2 i).2.1 j rfl
          rw [leftChoice, dif_pos hlong] at ht
          exact ((choice_spec _ _ _ _).mp ht hh.1).mpr ((visible_first A i hlong j on hc rfl).mp hh.2)
        · have hv : Vertex.arm i k = leaf i (hl i) := congrArg (Vertex.arm i) (Fin.ext he)
          rw [hv] at hh ⊢
          have ht := (h.2.2 i).2.2 ⟨ell i - 1, by have := hl i; omega⟩ rfl
          exact ((choice_spec _ _ _ _).mp ht hh.1).mpr ((visible_leaf _ A i (hl i)).mp hh.2)
    · intro hQ
      have hh := hq v hQ
      refine ⟨hh, ?_⟩
      cases v with
      | centre => exact False.elim (hm.1 hh)
      | arm i k =>
        rcases hm.2 i k hh with ⟨hk, hlong⟩ | he
        · have hv : Vertex.arm i k = firstLabel i hlong := congrArg (Vertex.arm i) (Fin.ext hk)
          rw [hv] at hh hQ ⊢
          let j : Fin (ell i) := ⟨first on, by cases on <;> simp [first] <;> omega⟩
          have ht := (h.2.2 i).2.1 j rfl
          rw [leftChoice, dif_pos hlong] at ht
          exact (visible_first A i hlong j on hc rfl).mpr (((choice_spec _ _ _ _).mp ht hh).mp hQ)
        · have hv : Vertex.arm i k = leaf i (hl i) := congrArg (Vertex.arm i) (Fin.ext he)
          rw [hv] at hh hQ ⊢
          have ht := (h.2.2 i).2.2 ⟨ell i - 1, by have := hl i; omega⟩ rfl
          exact (visible_leaf _ A i (hl i)).mpr (((choice_spec _ _ _ _).mp ht hh).mp hQ)
  · intro h
    refine ⟨hc',hA,fun i => ⟨independent_first hA on hc i, ?_, ?_⟩⟩
    · intro k hk
      by_cases hlong : 3 ≤ ell i
      · rw [leftChoice, dif_pos hlong]
        apply (choice_spec _ _ _ _).mpr
        intro hM
        have eq := has_project mask (fun _ => true) A (firstLabel i hlong)
        rw [h] at eq
        exact ⟨fun hQ => (visible_first A i hlong k on hc hk).mp (eq.mp hQ).2,
          fun ha => eq.mpr ⟨hM,(visible_first A i hlong k on hc hk).mpr ha⟩⟩
      · simp [leftChoice, hlong]
    · intro k hk
      have hw : Vertex.arm i k = leaf i (hl i) := congrArg (Vertex.arm i) (Fin.ext hk)
      change (rightChoice hl mask Q i = some true → Has A (.arm i k)) ∧
        (rightChoice hl mask Q i = some false → ¬ Has A (.arm i k))
      rw [hw]
      unfold rightChoice
      apply (choice_spec _ _ _ _).mpr
      intro hM
      have eq := has_project mask (fun _ => true) A (leaf i (hl i))
      rw [h] at eq
      exact ⟨fun hQ => (visible_leaf _ A i (hl i)).mp (eq.mp hQ).2,
        fun ha => eq.mpr ⟨hM,(visible_leaf _ A i (hl i)).mpr ha⟩⟩

/-- Both centre states are counted in one and the same trace fibre. -/
theorem completionWeight_eq {mask Q : VertexSet ell} (hl : ∀ i, 0 < ell i)
    (hm : AtEndpoints mask) (hq : Subset Q mask) (r : Nat) :
    WeightedErasure.completionWeight (objectList ell r) (project mask (fun _ => true)) Q =
      fixedFibreCount ell false (leftChoice mask Q) (rightChoice hl mask Q) r +
      fixedFibreCount ell true (leftChoice mask Q) (rightChoice hl mask Q) r := by
  classical
  unfold WeightedErasure.completionWeight objectList fixedFibreCount familyCard count
  rw [total_select, ← total_add]
  apply total_congr_on
  intro A _
  by_cases hR : RankIndependent r A
  · have hCard := hR.2
    cases hc : A .centre with
    | false =>
      have hn : ¬ InFibre true (leftChoice mask Q) (rightChoice hl mask Q) A := fun h =>
        Bool.noConfusion (show false = true from hc.symm.trans (h.1.mpr rfl))
      have ht := fibre_iff_project hl hm hq hR.1 false hc
      have hh := indicator_congr ht
      simp only [← hh]
      simp [indicator, hR, hCard, hn]
    | true =>
      have hn : ¬ InFibre false (leftChoice mask Q) (rightChoice hl mask Q) A := fun h =>
        Bool.noConfusion (h.1.mp hc)
      have ht := fibre_iff_project hl hm hq hR.1 true hc
      have hh := indicator_congr ht
      simp only [← hh]
      simp [indicator, hR, hCard, hn]
  · have hn (on : Bool) : ¬ (InFibre on (leftChoice mask Q) (rightChoice hl mask Q) A ∧ card A = r) :=
      fun h => hR ⟨h.1.2.1, h.2⟩
    simp [indicator,hR,hn]

theorem choice_true_iff {mask Q : VertexSet ell} {v : Vertex ell} (h : Subset Q mask) :
    choice mask Q v = some true ↔ Has Q v := by
  unfold choice Has
  by_cases ht : mask v = true
  · simp [ht]
  · have hv : Q v ≠ true := fun hq => ht (h v hq)
    simp [ht,hv]

private theorem count_at_site {n : Nat} (p : Fin n → Prop) (j : Fin n) :
    count (indices n) (fun k => k = j ∧ p k) = indicator (p j) := by
  classical
  by_cases h : p j
  · have he : count (indices n) (fun k => k = j ∧ p k) =
        count (indices n) (fun k => k = j) := by
      exact count_congr (fun k _ => ⟨And.left, fun he => ⟨he, he.symm ▸ h⟩⟩)
    rw [he, count_once (nodup_indices _) (mem_indices j)]
    simp [indicator,h]
  · rw [count_zero (p := fun k => k = j ∧ p k) (fun k _ h' => h (h'.1 ▸ h'.2))]
    simp [indicator,h]

theorem chosenCount_eq_card {mask Q : VertexSet ell} (hl : ∀ i, 0 < ell i)
    (hm : AtEndpoints mask) (hq : Subset Q mask) :
    chosenCount (leftChoice mask Q) (rightChoice hl mask Q) = card Q := by
  rw [card_arm_split]
  have hc : ¬ Has Q .centre := fun h => hm.1 (hq _ h)
  simp only [indicator, if_neg hc, Nat.zero_add]
  change chosenCount (leftChoice mask Q) (rightChoice hl mask Q) = _
  unfold chosenCount
  apply total_congr_on
  intro i _
  have hn := hl i
  let z : Fin (ell i) := ⟨ell i-1, by omega⟩
  let p : Fin (ell i) → Prop := fun k => Has Q (.arm i k)
  have he : indicator (rightChoice hl mask Q i = some true) = indicator (p z) :=
    indicator_congr (choice_true_iff hq)
  by_cases ht : 3 ≤ ell i
  · let a : Fin (ell i) := ⟨0, by omega⟩
    have hei : indicator (leftChoice mask Q i = some true) = indicator (p a) := by
      rw [leftChoice, dif_pos ht]
      exact indicator_congr (choice_true_iff hq)
    rw [hei, he, ← count_at_site p a, ← count_at_site p z]
    unfold count
    rw [← total_add]
    apply total_congr_on
    intro k _
    classical
    change indicator (k = a ∧ p k) + indicator (k = z ∧ p k) = indicator (p k)
    by_cases h : p k
    · have hloc := hm.2 i k (hq _ h)
      rcases hloc with ⟨hk, _⟩ | hk
      · have ha : k = a := Fin.ext hk
        have hne : k ≠ z := fun e => by
          have hpos := congrArg Fin.val e
          change k.val = ell i - 1 at hpos
          omega
        have hn : a ≠ z := fun e => hne (ha.trans e)
        have hpa : p a := ha ▸ h
        simp [indicator, ha, hn, hpa]
      · have hz : k = z := Fin.ext hk
        have hne : k ≠ a := fun e => by
          have hpos := congrArg Fin.val e
          change k.val = 0 at hpos
          omega
        have hn : z ≠ a := fun e => hne (hz.trans e)
        have hpz : p z := hz ▸ h
        simp [indicator, hz, hn, hpz]
    · simp [indicator, h]
  · rw [he, ← count_at_site p z]
    have hi0 : indicator (leftChoice mask Q i = some true) = 0 := by
      simp [leftChoice, ht, indicator]
    rw [hi0, Nat.zero_add]
    apply count_congr
    intro k _
    refine ⟨And.right, fun h => ⟨?_,h⟩⟩
    have hloc := hm.2 i k (hq _ h)
    rcases hloc with ⟨_, hlong⟩ | hk
    · exact False.elim (ht hlong)
    · exact Fin.ext hk

end General.EndpointLabels
