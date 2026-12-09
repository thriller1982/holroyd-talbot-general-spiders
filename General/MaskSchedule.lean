module

/- SPDX-License-Identifier: MIT -/
public import General.EndpointLabels
public import General.StageMoves

@[expose] public section

namespace General.MaskSchedule

open PairSeat WeightedErasure Projection EndpointLabels

variable {m : Nat} {ell : Fin m → Nat}

/-- All long-arm positions that must be erased from left to right. -/
def Interior (i : Fin m) (k : Fin (ell i)) : Prop :=
  2 ≤ k.val ∧ k.val + 3 ≤ ell i

def InProgressMask (mask : VertexSet ell) : Prop :=
  ¬ Has mask .centre ∧ ∀ (i : Fin m) (k : Fin (ell i)),
    Has mask (.arm i k) → (k.val = 0 ∧ 3 ≤ ell i) ∨ k.val = ell i - 1 ∨ Interior i k

def KeepLeaves (hl : ∀ i, 0 < ell i) (mask : VertexSet ell) : Prop :=
  ∀ i, Has mask (leaf i (hl i))

noncomputable def initialMask (ell : Fin m → Nat) : VertexSet ell :=
  ofPredicate (fun v => match v with
    | .centre => True
    | .arm i k => (k.val = 0 ∧ 3 ≤ ell i) ∨ k.val = ell i - 1 ∨ Interior i k)

theorem initialMask_has_centre (ell : Fin m → Nat) : Has (initialMask ell) .centre :=
  (ofPredicate_has _ _).mpr trivial

theorem initialMask_has_first {i : Fin m} {k : Fin (ell i)} (h : k.val = 0 ∧ 3 ≤ ell i) :
    Has (initialMask ell) (.arm i k) := (ofPredicate_has _ _).mpr (.inl h)

theorem initialMask_has_leaf (hl : ∀ i, 0 < ell i) : KeepLeaves hl (initialMask ell) := by
  intro i
  exact (ofPredicate_has _ _).mpr (.inr (.inl rfl))

theorem after_centre_inProgress (ell : Fin m → Nat) :
    InProgressMask (drop (initialMask ell) .centre) := by
  refine ⟨fun h => ((has_drop _ _ _).mp h).1 rfl, ?_⟩
  intro i k h
  exact (ofPredicate_has _ _).mp ((has_drop _ _ _).mp h).2

theorem keepLeaves_drop {hl : ∀ i, 0 < ell i} {mask : VertexSet ell}
    (h : KeepLeaves hl mask) {y : Vertex ell} (hne : ∀ i, leaf i (hl i) ≠ y) :
    KeepLeaves hl (drop mask y) :=
  fun i => (has_drop _ _ _).mpr ⟨hne i, h i⟩

theorem inProgress_drop {mask : VertexSet ell} (h : InProgressMask mask) (y : Vertex ell) :
    InProgressMask (drop mask y) :=
  ⟨fun hc => h.1 ((has_drop _ _ _).mp hc).2,
    fun i k hp => h.2 i k ((has_drop _ _ _).mp hp).2⟩

theorem endpoints_drop {mask : VertexSet ell} (h : AtEndpoints mask) (y : Vertex ell) :
    AtEndpoints (drop mask y) :=
  ⟨fun hc => h.1 ((has_drop _ _ _).mp hc).2,
    fun i k hp => h.2 i k ((has_drop _ _ _).mp hp).2⟩

theorem dominates_refl {ell : Fin m → Nat} (r : Nat) (project : VertexSet ell → VertexSet ell) :
    CompletionDominates (objectList ell r) Has project project :=
  fun G hG => ⟨G, hG, Nat.le_refl _⟩

theorem dominates_trans {ell : Fin m → Nat} {r : Nat} {P Q R : VertexSet ell → VertexSet ell}
    (h : CompletionDominates (objectList ell r) Has P Q)
    (h' : CompletionDominates (objectList ell r) Has Q R) :
    CompletionDominates (objectList ell r) Has P R := by
  intro G hG
  obtain ⟨J,hJ,hGJ⟩ := h G hG
  obtain ⟨U,hU,hJU⟩ := h' J hJ
  exact ⟨U,hU,Nat.le_trans hGJ hJU⟩

/-- Iterate only actual removals. Each accepted step loses one present
    label, no cycle or assertion about the mathematical rank is needed. -/
theorem finish_mask {ell : Fin m → Nat} (r : Nat) (good done : VertexSet ell → Prop)
    (step : ∀ mask, good mask → ¬ done mask →
      ∃ y, Has mask y ∧ good (drop mask y) ∧
        CompletionDominates (objectList ell r) Has
          (project mask (fun _ => true)) (project (drop mask y) (fun _ => true))) :
    ∀ mask, good mask →
      ∃ T, good T ∧ done T ∧ CompletionDominates (objectList ell r) Has
        (project mask (fun _ => true)) (project T (fun _ => true)) := by
  classical
  have work (fuel : Nat) : ∀ mask, card mask ≤ fuel → good mask →
      ∃ T, good T ∧ done T ∧ CompletionDominates (objectList ell r) Has
        (project mask (fun _ => true)) (project T (fun _ => true)) := by
    induction fuel with
    | zero =>
      intro M hM hgood
      by_cases hf : done M
      · exact ⟨M,hgood,hf,dominates_refl _ _⟩
      · obtain ⟨y,hy,_⟩ := step M hgood hf
        have h := drop_card_succ hy
        omega
    | succ fuel ih =>
      intro M hM hgood
      by_cases hf : done M
      · exact ⟨M,hgood,hf,dominates_refl _ _⟩
      · obtain ⟨y,hy,hgm,hm⟩ := step M hgood hf
        have h := drop_card_succ hy
        obtain ⟨T,hT,hTd,hh⟩ := ih (drop M y) (by omega) hgm
        exact ⟨T,hT,hTd,dominates_trans hm hh⟩
  intro M hM
  exact work (card M) M (Nat.le_refl _) hM

/-- If an internal label remains, one may select a least-depth present
    internal label within its arm. All positive positions before it have
    already been suppressed or erased. -/
theorem choose_internal {mask : VertexSet ell} (hm : InProgressMask mask) (hd : ¬ AtEndpoints mask) :
    ∃ (i : Fin m) (k : Fin (ell i)), Has mask (.arm i k) ∧ Interior i k ∧
      ∀ j : Fin (ell i), 0 < j.val → j.val < k.val → ¬ Has mask (.arm i j) := by
  classical
  have ex : ∃ (i : Fin m) (k : Fin (ell i)), Has mask (.arm i k) ∧ Interior i k := by
    apply Classical.byContradiction
    intro hn
    apply hd
    refine ⟨hm.1, ?_⟩
    intro i k hk
    rcases hm.2 i k hk with h | h | h
    · exact .inl h
    · exact .inr h
    · exact False.elim (hn ⟨i,k,hk,h⟩)
  obtain ⟨i,k,hk,hin⟩ := ex
  let S := select (indices (ell i)) (fun k => Has mask (.arm i k) ∧ Interior i k)
  have he : S ≠ [] := by
    intro h
    have hh : k ∈ S := mem_select.mpr ⟨mem_indices k,hk,hin⟩
    simp [h] at hh
  obtain ⟨p,hp,hmin⟩ := exists_least_int S he (fun j => (j.val : Int))
  have hp' := (mem_select.mp hp).2
  refine ⟨i,p,hp'.1,hp'.2,?_⟩
  intro j hj hlt hJ
  rcases hm.2 i j hJ with ⟨he,_⟩ | he | hj'
  · omega
  · have hpos := p.isLt
    omega
  · have hjS : j ∈ S := mem_select.mpr ⟨mem_indices j,hJ,hj'⟩
    have hpj := hmin j hjS
    omega

end General.MaskSchedule
