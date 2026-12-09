module

/- SPDX-License-Identifier: MIT -/
public import General.Model
public import General.WeightedErasure

@[expose] public section

namespace General.Projection

open PairSeat WeightedErasure

variable {m : Nat} {ell : Fin m → Nat}

/-- Decode one visible label. This function is not a relabelling of
    the underlying independent set. Inside a phase it only interprets names. -/
def decode (aligned : Fin m → Bool) (A : VertexSet ell) : Vertex ell → Option (Vertex ell)
  | .centre => some .centre
  | .arm i k =>
    if h : aligned i = true ∧ 3 ≤ ell i then
      if k.val = 0 then some (.arm i ⟨if A .centre then 1 else 0, by
        have hlen := h.2
        split <;> omega⟩)
      else if k.val = 1 then none else some (.arm i k)
    else some (.arm i k)

def visible (aligned : Fin m → Bool) (A : VertexSet ell) (v : Vertex ell) : Prop :=
  ∃ u, decode aligned A v = some u ∧ Has A u

def encode (aligned : Fin m → Bool) (A : VertexSet ell) : Vertex ell → Vertex ell
  | .centre => .centre
  | .arm i k =>
    if h : (aligned i = true ∧ 3 ≤ ell i) ∧ A .centre = true ∧ k.val = 1 then
      .arm i ⟨0, by have := h.1.2; omega⟩
    else .arm i k

theorem decode_encode {aligned : Fin m → Bool} {A : VertexSet ell} {v u : Vertex ell}
    (h : decode aligned A v = some u) : encode aligned A u = v := by
  cases v with
  | centre =>
    change some Vertex.centre = some u at h
    cases h
    rfl
  | arm i k =>
    by_cases hL : aligned i = true ∧ 3 ≤ ell i
    · by_cases h0 : k.val = 0
      · have hk : k = (⟨0, by have := hL.2; omega⟩ : Fin (ell i)) := Fin.ext h0
        by_cases hn : A .centre = true
        · simp only [decode, dif_pos hL, h0, if_true, hn, Option.some.injEq] at h
          subst u
          rw [hk]
          simp [encode, hL, hn]
        · simp only [decode, dif_pos hL, h0, if_true, if_neg hn, Option.some.injEq] at h
          subst u
          rw [hk]
          simp [encode, hn]
      · by_cases h1 : k.val = 1
        · simp [decode, hL, h0, h1] at h
        · simp only [decode, dif_pos hL, if_neg h0, if_neg h1, Option.some.injEq] at h
          subst u
          simp [encode, h1]
    · simp only [decode, dif_neg hL, Option.some.injEq] at h
      subst u
      simp [encode, hL]

theorem visible_iff_decode {aligned : Fin m → Bool} {A : VertexSet ell} {v u : Vertex ell}
    (h : decode aligned A v = some u) :
    visible aligned A v ↔ Has A u := by
  simp [visible, h]

/-- Keeping and aligning labels are independent operations. Vertices of
    the underlying independent set are not removed by changing the mask. -/
noncomputable def project (mask : VertexSet ell) (aligned : Fin m → Bool)
    (A : VertexSet ell) : VertexSet ell :=
  ofPredicate (fun v => Has mask v ∧ visible aligned A v)

theorem has_project (mask : VertexSet ell) (aligned : Fin m → Bool)
    (A : VertexSet ell) (v : Vertex ell) :
    Has (project mask aligned A) v ↔ Has mask v ∧ visible aligned A v :=
  ofPredicate_has _ _

noncomputable def drop (P : VertexSet ell) (y : Vertex ell) : VertexSet ell :=
  ofPredicate (fun v => v ≠ y ∧ Has P v)

theorem has_drop (P : VertexSet ell) (y v : Vertex ell) :
    Has (drop P y) v ↔ v ≠ y ∧ Has P v := ofPredicate_has _ _

theorem drop_inj {A B : VertexSet ell} {y : Vertex ell}
    (hA : Has A y) (hB : Has B y) (he : drop A y = drop B y) : A = B := by
  apply vertexSet_ext
  intro v
  by_cases hv : v = y
  · subst v
    exact iff_of_true hA hB
  · have eq : Has (drop A y) v ↔ Has (drop B y) v := by rw [he]
    rw [has_drop, has_drop] at eq
    exact ⟨fun h => (eq.mp ⟨hv, h⟩).2, fun h => (eq.mpr ⟨hv, h⟩).2⟩

theorem drop_project (mask : VertexSet ell) (aligned : Fin m → Bool)
    (A : VertexSet ell) (y : Vertex ell) :
    project (drop mask y) aligned A = drop (project mask aligned A) y := by
  apply vertexSet_ext
  intro v
  simp only [has_project, has_drop, and_assoc]

noncomputable def swapLabel (P : VertexSet ell) (src dst : Vertex ell) : VertexSet ell :=
  ofPredicate (fun v => v = dst ∨ (v ≠ src ∧ Has P v))

theorem has_swapLabel (P : VertexSet ell) (src dst v : Vertex ell) :
    Has (swapLabel P src dst) v ↔ v = dst ∨ (v ≠ src ∧ Has P v) :=
  ofPredicate_has _ _

theorem swapLabel_inj {A B : VertexSet ell} {src dst : Vertex ell}
    (hn : src ≠ dst) (hA : Has A src ∧ ¬ Has A dst)
    (hB : Has B src ∧ ¬ Has B dst) (he : swapLabel A src dst = swapLabel B src dst) :
    A = B := by
  apply vertexSet_ext
  intro v
  by_cases hs : v = src
  · subst v
    exact iff_of_true hA.1 hB.1
  by_cases hd : v = dst
  · subst v
    exact iff_of_false hA.2 hB.2
  have eq : Has (swapLabel A src dst) v ↔ Has (swapLabel B src dst) v := by rw [he]
  rw [has_swapLabel, has_swapLabel] at eq
  exact ⟨fun h => ((eq.mp (.inr ⟨hs, h⟩)).resolve_left hd).2,
    fun h => ((eq.mpr (.inr ⟨hs, h⟩)).resolve_left hd).2⟩

theorem visible_unaligned (A : VertexSet ell) (v : Vertex ell) :
    visible (fun _ => false) A v ↔ Has A v := by
  apply visible_iff_decode
  cases v with
  | centre => rfl
  | arm i k => simp [decode]

theorem visible_leaf (aligned : Fin m → Bool) (A : VertexSet ell) (i : Fin m)
    (hi : 0 < ell i) : visible aligned A (leaf i hi) ↔ Has A (leaf i hi) := by
  apply visible_iff_decode
  change decode aligned A (.arm i ⟨ell i - 1, by omega⟩) = _
  simp only [decode]
  split
  · next h =>
    have hlen := h.2
    have h0 : ell i - 1 ≠ 0 := by omega
    have h1 : ell i - 1 ≠ 1 := by omega
    simp [h0, h1, leaf]
  · rfl

theorem project_card_le (mask : VertexSet ell) (aligned : Fin m → Bool)
    (A : VertexSet ell) : card (project mask aligned A) ≤ card A := by
  rw [card_eq_count, card_eq_count, count_length, count_length]
  calc
    (select (vertices ell).items (Has (project mask aligned A))).length ≤
        ((select (vertices ell).items (Has A)).map (encode aligned A)).length := by
      apply length_le_of_subset (nodup_select (vertices ell).nodup _)
      intro v hv
      obtain ⟨u, hdu, hu⟩ := ((has_project _ _ _ _).mp (mem_select.mp hv).2).2
      exact List.mem_map.mpr ⟨u, mem_select.mpr ⟨(vertices ell).full u, hu⟩, decode_encode hdu⟩
    _ = _ := by simp

theorem drop_card_succ {A : VertexSet ell} {y : Vertex ell} (hy : Has A y) :
    card (drop A y) + 1 = card A := by
  rw [card_eq_count, card_eq_count, ← count_once (vertices ell).nodup ((vertices ell).full y)]
  unfold count
  rw [← total_add]
  apply total_congr_on
  intro v _
  classical
  by_cases hv : v = y
  · subst v
    simp [indicator, has_drop, hy]
  · simp [indicator, has_drop, hv]

theorem terminal_projection (mask : VertexSet ell) (aligned : Fin m → Bool)
    (A : VertexSet ell) (i : Fin m) (hi : 0 < ell i)
    (hm : ∀ v, Has mask v ↔ v = leaf i hi) (v : Vertex ell) :
    Has (project mask aligned A) v ↔ v = leaf i hi ∧ Has A (leaf i hi) := by
  rw [has_project, hm]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, (visible_leaf aligned A i hi).mp h⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, (visible_leaf aligned A i hi).mpr h⟩

noncomputable def objectList (ell : Fin m → Nat) (r : Nat) : List (VertexSet ell) :=
  select (vertexSets ell).items (RankIndependent r)

theorem mem_objectList {r : Nat} {A : VertexSet ell} :
    A ∈ objectList ell r ↔ RankIndependent r A :=
  ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨(vertexSets ell).full _, h⟩⟩

theorem objectList_nodup (ell : Fin m → Nat) (r : Nat) : (objectList ell r).Nodup :=
  nodup_select (vertexSets ell).nodup _

theorem count_leaf_objects (r : Nat) (z : Vertex ell) :
    count (objectList ell r) (fun A => Has A z) = (vertexStar r z).items.length := by
  rw [← vertexStar_card]
  change count (select _ (RankIndependent r)) (fun A => Has A z) =
    count _ (starPredicate r z)
  unfold count
  rw [total_select]
  apply total_congr_on
  intro A _
  by_cases h : RankIndependent r A
  · have hs : starPredicate r z A ↔ Has A z := ⟨fun hh => hh.2, fun hz => ⟨h, hz⟩⟩
    rw [indicator_congr hs]
    simp [indicator,h]
  · have hs : ¬ starPredicate r z A := fun hh => h hh.1
    simp [indicator,h,hs]

/-- End-to-end bookkeeping, *conditional on* actual projection and erasure
    certificates. It never assumes a star bound or imposes a rank restriction. -/
theorem graph_bound_from_stages (r : Nat) (z : Vertex ell) (n : Nat)
    (stage : Nat → VertexSet ell → VertexSet ell)
    (moves : ∀ s, s < n → CompletionDominates (objectList ell r) Has (stage s) (stage (s+1)))
    {F : VertexSet ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (init : ∀ A B, F A → F B → Intersect (stage 0 A) (stage 0 B))
    (final : ∀ A ∈ objectList ell r, ∀ v, Has (stage n A) v ↔ v = z ∧ Has A z) :
    familyCard F ≤ (vertexStar r z).items.length := by
  let L := select (vertexSets ell).items F
  have hL : L.Nodup := nodup_select (vertexSets ell).nodup F
  have hlen : familyCard F = L.length := count_length _ _
  rw [hlen, ← count_leaf_objects]
  exact family_le_of_completion_stages (vertexSets ell) (objectList ell r) Has stage n moves L hL
    (fun A hA => mem_objectList.mpr (hRank A (mem_select.mp hA).2))
    (fun A hA B hB => init A B (mem_select.mp hA).2 (mem_select.mp hB).2)
    z (fun A => Has A z) final

end General.Projection
