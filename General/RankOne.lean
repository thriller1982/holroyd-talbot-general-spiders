module

/- SPDX-License-Identifier: MIT -/
public import General.Model

@[expose] public section

namespace General

open PairSeat

variable {m : Nat} {ell : Fin m → Nat}

noncomputable def singletonSet (v : Vertex ell) : VertexSet ell :=
  ofPredicate (· = v)

theorem singletonSet_has (v u : Vertex ell) : Has (singletonSet v) u ↔ u = v :=
  ofPredicate_has _ _

theorem singletonSet_rank (v : Vertex ell) : RankIndependent 1 (singletonSet v) := by
  constructor
  · intro u w hu hw
    rw [(singletonSet_has _ _).mp hu, (singletonSet_has _ _).mp hw]
    exact edge_irrefl _
  · rw [card_eq_count]
    have h : count (vertices ell).items (Has (singletonSet v)) =
        count (vertices ell).items (fun u => u = v) :=
      count_congr (fun u _ => singletonSet_has _ _)
    rw [h, count_once (vertices ell).nodup ((vertices ell).full v)]

private theorem has_of_filter_mem {A : VertexSet ell} {v : Vertex ell}
    (h : v ∈ (vertices ell).items.filter A) : Has A v := (List.mem_filter.mp h).2

private theorem filter_mem_of_has {A : VertexSet ell} {v : Vertex ell}
    (h : Has A v) : v ∈ (vertices ell).items.filter A :=
  List.mem_filter.mpr ⟨(vertices ell).full v, h⟩

theorem rank_one_singleton {A : VertexSet ell} (h : RankIndependent 1 A) :
    ∃ v, A = singletonSet v := by
  let L := (vertices ell).items.filter A
  have hc : L.length = 1 := h.2
  cases hl : L with
  | nil => simp [hl] at hc
  | cons v xs =>
    have hz : xs.length = 0 := by simpa [hl] using hc
    have hz0 : xs = [] := by cases xs with | nil => rfl | cons u us => simp at hz
    subst xs
    refine ⟨v, vertexSet_ext (fun u => ?_)⟩
    rw [singletonSet_has]
    constructor
    · intro hu
      have hm : u ∈ L := filter_mem_of_has hu
      simpa [hl] using hm
    · intro hu
      subst u
      apply has_of_filter_mem
      change v ∈ L
      simp [hl]

theorem rank_one_star_iff (v : Vertex ell) (A : VertexSet ell) :
    starPredicate 1 v A ↔ A = singletonSet v := by
  constructor
  · rintro ⟨h, hv⟩
    obtain ⟨u, rfl⟩ := rank_one_singleton h
    have e := (singletonSet_has _ _).mp hv
    subst u
    rfl
  · rintro rfl
    exact ⟨singletonSet_rank v, (singletonSet_has _ _).mpr rfl⟩

theorem rank_one_star_card (v : Vertex ell) : (vertexStar 1 v).items.length = 1 := by
  rw [← vertexStar_card]
  change count (vertexSets ell).items (starPredicate 1 v) = 1
  have h : count (vertexSets ell).items (starPredicate 1 v) =
      count (vertexSets ell).items (fun A => A = singletonSet v) :=
    count_congr (fun A _ => rank_one_star_iff _ _)
  rw [h, count_once (vertexSets ell).nodup ((vertexSets ell).full (singletonSet v))]

theorem rank_one_family_le {F : VertexSet ell → Prop}
    (hRank : ∀ A, F A → RankIndependent 1 A) (hMeet : Intersecting F) (z : Vertex ell) :
    familyCard F ≤ (vertexStar 1 z).items.length := by
  classical
  by_cases hn : ∃ A, F A
  · obtain ⟨A, hA⟩ := hn
    obtain ⟨v, rfl⟩ := rank_one_singleton (hRank A hA)
    have hsub : ∀ B, F B → starPredicate 1 v B := by
      intro B hB
      obtain ⟨u, hu, hb⟩ := hMeet hA hB
      have e := (singletonSet_has _ _).mp hu
      exact ⟨hRank B hB, e ▸ hb⟩
    have h : familyCard F ≤ familyCard (starPredicate 1 v) := by
      unfold familyCard count
      apply total_mono
      intro B _
      by_cases hB : F B
      · simp [indicator, hB, hsub B hB]
      · simp [indicator, hB]
    rw [vertexStar_card, rank_one_star_card, ← rank_one_star_card z] at h
    exact h
  · rw [rank_one_star_card]
    change count (vertexSets ell).items F ≤ 1
    rw [count_zero (fun A _ hA => hn ⟨A, hA⟩)]
    decide

end General
