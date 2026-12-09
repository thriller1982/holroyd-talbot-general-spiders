module

/- SPDX-License-Identifier: MIT -/
public import General.Projection
public import General.ArmMoves

@[expose] public section

namespace General.EndpointDrop

open PairSeat
open Projection (decode visible project has_project decode_encode objectList mem_objectList objectList_nodup)
open ArmMoves (has_drop independent_drop card_drop insert_drop)

variable {m : Nat} {ell : Fin m → Nat}

theorem decode_same_centre {aligned : Fin m → Bool} {A B : VertexSet ell}
    (h : A .centre = B .centre) (v : Vertex ell) : decode aligned A v = decode aligned B v := by
  cases v with
  | centre => rfl
  | arm i k => simp [decode, h]

theorem decode_arm_ne_centre {aligned : Fin m → Bool} {A : VertexSet ell}
    {y u : Vertex ell} (hy : y ≠ .centre) (hd : decode aligned A y = some u) : u ≠ .centre := by
  intro e
  subst u
  cases y with
  | centre => exact hy rfl
  | arm i k =>
    by_cases h : aligned i = true ∧ 3 ≤ ell i
    · by_cases h0 : k.val = 0
      · simp [decode, h, h0] at hd
      · by_cases h1 : k.val = 1 <;> simp [decode,h,h0,h1] at hd
    · simp [decode,h] at hd

theorem drop_centre_same (A : VertexSet ell) {u : Vertex ell} (hu : u ≠ .centre) :
    ArmMoves.drop A u .centre = A .centre := by
  cases hA : A .centre <;> cases hB : ArmMoves.drop A u .centre
  · rfl
  · have hh : Has (ArmMoves.drop A u) .centre := hB
    have old := ((has_drop _ _ _).mp hh).1
    simp [Has,hA] at old
  · have hh : Has (ArmMoves.drop A u) .centre := (has_drop _ _ _).mpr ⟨hA, Ne.symm hu⟩
    simp [Has,hB] at hh
  · rfl

theorem drop_actual_project {mask A : VertexSet ell} {aligned : Fin m → Bool}
    {y u : Vertex ell} (hy : y ≠ .centre) (hd : decode aligned A y = some u) :
    project mask aligned (ArmMoves.drop A u) = Projection.drop (project mask aligned A) y := by
  have hc := drop_centre_same A (decode_arm_ne_centre hy hd)
  apply vertexSet_ext
  intro v
  rw [has_project, Projection.has_drop, has_project]
  constructor
  · intro ⟨hm,w,hdw,hw⟩
    rw [decode_same_centre hc] at hdw
    obtain ⟨hA,hu⟩ := (has_drop _ _ _).mp hw
    refine ⟨?_, hm, w, hdw, hA⟩
    intro he
    subst v
    exact hu (Option.some.inj (hdw.symm.trans hd))
  · rintro ⟨hne, hm,w,hdw,hw⟩
    have hwu : w ≠ u := by
      intro he
      subst w
      exact hne ((decode_encode hdw).symm.trans (decode_encode hd))
    exact ⟨hm,w, (decode_same_centre hc v).trans hdw,(has_drop _ _ _).mpr ⟨hw,hwu⟩⟩

noncomputable def dropDecoded (aligned : Fin m → Bool) (y : Vertex ell) (A : VertexSet ell) :
    VertexSet ell :=
  match decode aligned A y with
  | none => A
  | some u => ArmMoves.drop A u

theorem dropDecoded_eq {A : VertexSet ell} {aligned : Fin m → Bool} {y u : Vertex ell}
    (hd : decode aligned A y = some u) :
    dropDecoded aligned y A = ArmMoves.drop A u := by simp [dropDecoded, hd]

/-- §5 first inequality: erasing a held physical point gives a rank r−1
    completion of the prescribed trace. The centre state is unchanged, so
    the erased point is determined by the output and the deleted label. -/
theorem completion_inject_drop {r : Nat} {aligned : Fin m → Bool} {mask P : VertexSet ell}
    {y : Vertex ell} (hy : y ≠ .centre) (hyP : Has P y) :
    WeightedErasure.completionWeight (objectList ell r) (project mask aligned) P ≤
      WeightedErasure.completionWeight (objectList ell (r-1)) (project mask aligned)
        (Projection.drop P y) := by
  let S := select (objectList ell r) (fun A => project mask aligned A = P)
  let T := select (objectList ell (r-1)) (fun A => project mask aligned A = Projection.drop P y)
  let f := dropDecoded aligned y
  have hdata (A) (hA : A ∈ S) :
      RankIndependent r A ∧ project mask aligned A = P ∧ ∃ u,
        decode aligned A y = some u ∧ Has A u := by
    obtain ⟨ha,hp⟩ := mem_select.mp hA
    have h' : Has (project mask aligned A) y := hp.symm ▸ hyP
    exact ⟨mem_objectList.mp ha, hp, ((has_project _ _ _ _).mp h').2⟩
  have hinj (A : VertexSet ell) (hA : A ∈ S) (B : VertexSet ell) (hB : B ∈ S) :
      f A = f B → A = B := by
    intro he
    obtain ⟨_,_,u,hdu,hu⟩ := hdata A hA
    obtain ⟨_,_,w,hdw,hw⟩ := hdata B hB
    change dropDecoded aligned y A = dropDecoded aligned y B at he
    rw [dropDecoded_eq hdu, dropDecoded_eq hdw] at he
    have hcA := drop_centre_same A (decode_arm_ne_centre hy hdu)
    have hcB := drop_centre_same B (decode_arm_ne_centre hy hdw)
    rw [he] at hcA
    have hc : A .centre = B .centre := hcA.symm.trans hcB
    have hx := decode_same_centre (aligned := aligned) hc y
    rw [hdu,hdw] at hx
    have h := Option.some.inj hx
    subst w
    have he2 := congrArg (fun Z => ArmMoves.insert Z u) he
    simpa [insert_drop hu, insert_drop hw] using he2
  have hmap (A : VertexSet ell) (hA : A ∈ S) : f A ∈ T := by
    obtain ⟨hI,hp,u,hd,hu⟩ := hdata A hA
    change dropDecoded aligned y A ∈ T
    rw [dropDecoded_eq hd]
    have hcard := card_drop hu
    have hr := hI.2
    exact mem_select.mpr ⟨mem_objectList.mpr ⟨independent_drop hI.1, by omega⟩,
      (drop_actual_project hy hd).trans (congrArg (fun Q => Projection.drop Q y) hp)⟩
  rw [WeightedErasure.completionWeight, WeightedErasure.completionWeight, count_length, count_length]
  change S.length ≤ T.length
  rw [← List.length_map f]
  exact length_le_of_subset (nodup_map_on f (nodup_select (objectList_nodup _ _) _) hinj)
    (fun B hB => by obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB; exact hmap A hA)

end General.EndpointDrop
