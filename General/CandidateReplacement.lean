module

/- SPDX-License-Identifier: MIT -/
public import General.CompletionCapacity
public import General.Projection
public import General.ArmMoves

@[expose] public section

namespace General.Replacement

open PairSeat
open Projection (project has_project objectList mem_objectList)
open ArmMoves (insert has_insert card_insert independent_insert)

variable {m : Nat} {ell : Fin m → Nat}

/-- A candidate is a physical noncentre vertex. Bad trace labels and the
    two reserved physical positions are independent exclusions. -/
def AllowedChoice (A bad : VertexSet ell) (bans : List (Vertex ell)) (v : Vertex ell) : Prop :=
  ArmCandidate A v ∧ ¬ Has bad v ∧ v ∉ bans

noncomputable def choices (A bad : VertexSet ell) (bans : List (Vertex ell)) : List (Vertex ell) :=
  select (vertices ell).items (AllowedChoice A bad bans)

theorem choices_nodup (A bad : VertexSet ell) (bans : List (Vertex ell)) :
    (choices A bad bans).Nodup := nodup_select (vertices ell).nodup _

theorem mem_choices {A bad : VertexSet ell} {bans : List (Vertex ell)} {v : Vertex ell} :
    v ∈ choices A bad bans ↔ AllowedChoice A bad bans v :=
  ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨(vertices ell).full _, h⟩⟩

theorem enough_choices (A bad : VertexSet ell) (bans : List (Vertex ell)) :
    armCandidates A ≤ (choices A bad bans).length + card bad + bans.length := by
  classical
  have hb : count (vertices ell).items (fun v => v ∈ bans) ≤ bans.length := by
    rw [count_length]
    exact length_le_of_subset (nodup_select (vertices ell).nodup _) (fun _ h => (mem_select.mp h).2)
  have hc : armCandidates A ≤
      count (vertices ell).items (AllowedChoice A bad bans) + card bad +
        count (vertices ell).items (fun v => v ∈ bans) := by
    rw [card_eq_count]
    unfold armCandidates count
    rw [← total_add, ← total_add]
    apply total_mono
    intro v _
    by_cases h : ArmCandidate A v
    · by_cases h1 : Has bad v
      · by_cases h2 : v ∈ bans <;> simp [AllowedChoice, indicator,h,h1,h2]
      · by_cases h2 : v ∈ bans
        · simp [indicator,h,h2]
        · simp [AllowedChoice,indicator,h,h1,h2]
    · simp [indicator,h]
  rw [count_length] at hc
  change armCandidates A ≤ (choices A bad bans).length + card bad + _ at hc
  omega

theorem choice_is_arm {A bad : VertexSet ell} {bans : List (Vertex ell)} {v : Vertex ell}
    (h : v ∈ choices A bad bans) : v ≠ .centre ∧ CanExtend A v := by
  have hc := (mem_choices.mp h).1
  cases v with
  | centre => exact False.elim hc
  | arm i k =>
    refine ⟨?_, hc⟩
    intro he
    cases he

theorem choice_insert_rank {A bad : VertexSet ell} {bans : List (Vertex ell)} {v : Vertex ell}
    (h : v ∈ choices A bad bans) {r : Nat} (hr : 1 ≤ r)
    (hi : Independent A) (hc : card A = r - 1) :
    RankIndependent r (insert A v) := by
  have ht := (choice_is_arm h).2
  exact ⟨independent_insert hi (fun u hu he => ht.2 u hu (edge_symm.mp he)), by
    rw [card_insert ht.1, hc]
    omega⟩

theorem choice_insert_noCentre {A bad : VertexSet ell} {bans : List (Vertex ell)} {v : Vertex ell}
    (h : v ∈ choices A bad bans) (ho : ¬ Has A .centre) :
    ¬ Has (insert A v) .centre := by
  intro hh
  exact ((has_insert _ _ _).mp hh).elim ho (fun he => (choice_is_arm h).1 he.symm)

theorem choice_insert_inj {A bad₁ bad₂ : VertexSet ell} {bans₁ bans₂ : List (Vertex ell)}
    {u v : Vertex ell} (hu : u ∈ choices A bad₁ bans₁) (_hv : v ∈ choices A bad₂ bans₂)
    (h : insert A u = insert A v) : u = v := by
  have hx : Has (insert A u) u := (has_insert _ _ _).mpr (.inr rfl)
  rw [h] at hx
  exact ((has_insert _ _ _).mp hx).resolve_left (choice_is_arm hu).2.1

theorem completion_exists_of_positive {r : Nat} {p : VertexSet ell → VertexSet ell}
    {Q : VertexSet ell} (h : 0 < WeightedErasure.completionWeight (objectList ell r) p Q) :
    ∃ B, RankIndependent r B ∧ p B = Q := by
  rw [WeightedErasure.completionWeight, count_length] at h
  cases e : select (objectList ell r) (fun B => p B = Q) with
  | nil => simp [e] at h
  | cons B L =>
    have hb : B ∈ select (objectList ell r) (fun B => p B = Q) := by simp [e]
    exact ⟨B, mem_objectList.mp (mem_select.mp hb).1,(mem_select.mp hb).2⟩

theorem forbidden_card {r : Nat} {mask : VertexSet ell} {aligned : Fin m → Bool}
    {Q : VertexSet ell} {y : Vertex ell} (hy : Has Q y)
    (h : 0 < WeightedErasure.completionWeight (objectList ell r) (project mask aligned) Q) :
    card (Projection.drop Q y) ≤ r - 1 := by
  obtain ⟨B, hB, hQ⟩ := completion_exists_of_positive h
  have hp := Projection.project_card_le mask aligned B
  have hdrop := Projection.drop_card_succ hy
  rw [hQ, hB.2] at hp
  omega

/-- Bad neighbours cost at most r−1 possible physical vertices; up to
    two explicitly reserved vertices may additionally be excluded. -/
theorem good_insertions {r : Nat} {D bad : VertexSet ell} (hr : 1 ≤ r)
    (hc : card bad ≤ r-1) (hs : 2 * r ≤ armCandidates D) :
    r + 1 ≤ (choices D bad []).length := by
  have h := enough_choices D bad []
  simp at h
  omega

theorem good_marked_insertions {r : Nat} {D bad : VertexSet ell} {y w : Vertex ell}
    (hc : card bad ≤ r-1) (hs : 2 * r + 1 ≤ armCandidates D) :
    r ≤ (choices D bad [y,w]).length := by
  have h := enough_choices D bad [y,w]
  simp at h
  omega

def edgeByChoice (base bad : VertexSet ell) (bans : List (Vertex ell))
    (target : VertexSet ell) : Prop :=
  ∃ v ∈ choices base bad bans, insert base v = target

theorem row_of_choices (objects : List (VertexSet ell)) (D bad : VertexSet ell)
    (bans : List (Vertex ell)) (hvalid : ∀ v ∈ choices D bad bans, insert D v ∈ objects) :
    (choices D bad bans).length ≤ count objects (edgeByChoice D bad bans) := by
  rw [count_length, ← List.length_map (insert D)]
  apply length_le_of_subset (nodup_map_on (insert D) (choices_nodup D bad bans)
    (fun u hu v hv h => choice_insert_inj hu hv h))
  intro B hB
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hB
  exact mem_select.mpr ⟨hvalid v hv,v,hv,rfl⟩

/-- Distinct predecessor sources use distinct inserted positions of a
    fixed target: deleting the inserted position recovers the intermediate
    set, from which the source is recovered. -/
theorem column_of_choices (sources : List (VertexSet ell)) (hs : sources.Nodup)
    (base bad : VertexSet ell → VertexSet ell) (bans : VertexSet ell → List (Vertex ell))
    (T : VertexSet ell) (charge : List (Vertex ell))
    (recover : ∀ A ∈ sources, ∀ B ∈ sources, base A = base B → A = B)
    (hcharge : ∀ A ∈ sources, ∀ v ∈ choices (base A) (bad A) (bans A),
      insert (base A) v = T → v ∈ charge) :
    count sources (fun A => edgeByChoice (base A) (bad A) (bans A) T) ≤ charge.length := by
  classical
  let L := select sources (fun A => edgeByChoice (base A) (bad A) (bans A) T)
  let wit (a : {A // A ∈ L}) :
      ∃ v ∈ choices (base a.val) (bad a.val) (bans a.val), insert (base a.val) v = T :=
    (mem_select.mp a.property).2
  let pick (a : {A // A ∈ L}) := Classical.choose (wit a)
  have pick_spec (a : {A // A ∈ L}) :
      pick a ∈ choices (base a.val) (bad a.val) (bans a.val) ∧ insert (base a.val) (pick a) = T :=
    Classical.choose_spec (wit a)
  have pick_inj (a b : {A // A ∈ L}) (h : pick a = pick b) : a = b := by
    apply Subtype.ext
    apply recover a.val (mem_select.mp a.property).1 b.val (mem_select.mp b.property).1
    have hu := (ArmMoves.drop_insert (choice_is_arm (pick_spec a).1).2.1).symm
    rw [(pick_spec a).2] at hu
    have hv := (ArmMoves.drop_insert (choice_is_arm (pick_spec b).1).2.1).symm
    rw [(pick_spec b).2] at hv
    rw [hu,hv,h]
  rw [count_length]
  change L.length ≤ charge.length
  have nL : L.Nodup := nodup_select hs _
  rw [← (show L.attach.length = L.length from List.length_attach), ← List.length_map pick]
  apply length_le_of_subset (nodup_map_on pick (nodup_attach nL) (fun a _ b _ hab => pick_inj a b hab))
  intro v hv
  obtain ⟨A,_,rfl⟩ := List.mem_map.mp hv
  exact hcharge A.val (mem_select.mp A.property).1 _ (pick_spec A).1 (pick_spec A).2

/-- Any inserted point belongs to the target, yielding the universal edge
    column bound r. A separately reserved marker cuts that bound to r−1. -/
theorem inserted_in_target {A T : VertexSet ell} {v : Vertex ell} (h : insert A v = T) :
    Has T v := h ▸ (has_insert _ _ _).mpr (.inr rfl)

theorem charge_full (T : VertexSet ell) :
    (select (vertices ell).items (Has T)).length = card T := by
  rw [card_eq_count, count_length]

theorem charge_missing {T : VertexSet ell} {w : Vertex ell} (hw : Has T w) :
    (select (vertices ell).items (Has (Projection.drop T w))).length + 1 = card T := by
  rw [charge_full]
  exact Projection.drop_card_succ hw

end General.Replacement
