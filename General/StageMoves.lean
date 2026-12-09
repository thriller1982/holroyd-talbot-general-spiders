module

/- SPDX-License-Identifier: MIT -/
public import General.ArmMoves
public import General.Projection
public import General.CompletionCapacity

@[expose] public section

namespace General.StageMoves

open ArmMoves Projection

variable {m : Nat} {ell : Fin m → Nat}

def AllAligned (ell : Fin m → Nat) (aligned : Fin m → Bool) : Prop :=
  ∀ i, 3 ≤ ell i → aligned i = true

private theorem eq_true_or_false (h : ¬ Has A (.centre : Vertex ell)) : A .centre = false := by
  cases hA : A .centre with
  | false => rfl
  | true => exact False.elim (h hA)

def Suppressed (aligned : Fin m → Bool) : Vertex ell → Prop
  | .centre => False
  | .arm i k => (aligned i = true ∧ 3 ≤ ell i) ∧ k.val = 1

theorem decode_off {aligned : Fin m → Bool} {A : VertexSet ell} {v : Vertex ell}
    (hc : ¬ Has A .centre) (h : ¬ Suppressed aligned v) :
    decode aligned A v = some v := by
  cases v with
  | centre => rfl
  | arm i k =>
    by_cases hL : aligned i = true ∧ 3 ≤ ell i
    · have h1 : k.val ≠ 1 := fun e => h ⟨hL,e⟩
      by_cases h0 : k.val = 0
      · have hk : k = (⟨0,by have := hL.2; omega⟩ : Fin (ell i)) := Fin.ext h0
        simp [decode, hL, h0, eq_true_or_false hc, hk]
      · simp [decode, hL, h0, h1]
    · simp [decode, hL]

theorem decode_suppressed {aligned : Fin m → Bool} {A : VertexSet ell} {v : Vertex ell}
    (h : Suppressed aligned v) : decode aligned A v = none := by
  cases v with
  | centre => exact False.elim h
  | arm i k =>
    obtain ⟨hL,h1⟩ := h
    have h0 : k.val ≠ 0 := by omega
    simp [decode, hL, h0, h1]

theorem visible_off {aligned : Fin m → Bool} {A : VertexSet ell} {v : Vertex ell}
    (hc : ¬ Has A .centre) :
    visible aligned A v ↔ ¬ Suppressed aligned v ∧ Has A v := by
  classical
  by_cases h : Suppressed aligned v
  · simp [visible, decode_suppressed (A := A) h,h]
  · rw [visible_iff_decode (decode_off hc h)]
    simp [h]

theorem uncentreMembership {A : VertexSet ell} {v : Vertex ell} (hv : v ≠ .centre) :
    Has (uncentre A) ((uncentreTransport ell).f v) ↔ Has A v := by
  rw [uncentre, has_push, ArmMoves.has_drop]
  simp [hv]

theorem decode_uncentre_image {aligned : Fin m → Bool} (ha : AllAligned ell aligned)
    {A : VertexSet ell} (hc : Has A .centre) {v u : Vertex ell}
    (h : decode aligned A v = some u) (hv : v ≠ .centre) :
    u ≠ .centre ∧ (uncentreTransport ell).f u = v := by
  cases v with
  | centre => exact False.elim (hv rfl)
  | arm i k =>
    by_cases h3 : 3 ≤ ell i
    · have hl := And.intro (ha i h3) h3
      by_cases h0 : k.val = 0
      · simp only [decode, dif_pos hl, h0, if_true, show A .centre = true from hc,
          Option.some.injEq] at h
        subst u
        refine ⟨(by intro he; cases he), ?_⟩
        change Vertex.arm i ((translateCentredArm ell i).f ⟨1,by omega⟩) = .arm i k
        rw [translateCentredArm, dif_pos h3]
        apply congrArg (Vertex.arm i)
        apply Fin.ext
        change rightNat 0 1 1 = k.val
        simp [rightNat,h0]
      · by_cases h1 : k.val = 1
        · simp [decode,hl,h0,h1] at h
        · simp only [decode,dif_pos hl,if_neg h0,if_neg h1,Option.some.injEq] at h
          subst u
          refine ⟨(by intro he; cases he), ?_⟩
          change Vertex.arm i ((translateCentredArm ell i).f k) = .arm i k
          rw [translateCentredArm, dif_pos h3]
          apply congrArg (Vertex.arm i)
          apply Fin.ext
          have hlt : ¬ (0 ≤ k.val ∧ k.val < 1) := by omega
          change rightNat 0 1 k.val = k.val
          rw [rightNat, if_neg h1, if_neg hlt]
    · have hl : ¬ (aligned i = true ∧ 3 ≤ ell i) := fun h => h3 h.2
      simp only [decode, dif_neg hl, Option.some.injEq] at h
      subst u
      refine ⟨(by intro he; cases he), ?_⟩
      change Vertex.arm i ((translateCentredArm ell i).f k) = .arm i k
      rw [translateCentredArm,dif_neg h3]
      rfl

theorem project_uncentre (mask : VertexSet ell) {aligned : Fin m → Bool}
    (ha : AllAligned ell aligned) {A : VertexSet ell} (hc : Has A .centre) :
    project mask aligned (uncentre A) = Projection.drop (project mask aligned A) .centre := by
  classical
  apply vertexSet_ext
  intro v
  rw [has_project, Projection.has_drop, has_project]
  by_cases hv : v = .centre
  · subst v
    rw [visible_iff_decode (show decode aligned (uncentre A) .centre = some .centre from rfl)]
    simp [uncentre_noCentre]
  by_cases hs : Suppressed aligned v
  · simp [visible, decode_suppressed (A := A) hs, decode_suppressed (A := uncentre A) hs]
  · obtain ⟨u, hdu⟩ : ∃ u, decode aligned A v = some u := by
      cases v with
      | centre => exact ⟨_,rfl⟩
      | arm i k =>
        by_cases hl : aligned i = true ∧ 3 ≤ ell i
        · have h1 : k.val ≠ 1 := fun h => hs ⟨hl,h⟩
          by_cases h0 : k.val = 0
          · refine ⟨.arm i ⟨1,by have := hl.2; omega⟩,?_⟩
            simp [decode,hl,h0,show A .centre = true from hc]
          · exact ⟨.arm i k, by simp [decode,hl,h0,h1]⟩
        · exact ⟨.arm i k, by simp [decode,hl]⟩
    obtain ⟨hu, he⟩ := decode_uncentre_image ha hc hdu hv
    have hmem := uncentreMembership (A := A) hu
    rw [he] at hmem
    rw [visible_off (uncentre_noCentre A), visible_iff_decode hdu, hmem]
    simp [hs,hv]

theorem insert_noCentre {A : VertexSet ell} {v : Vertex ell}
    (hc : ¬ Has A .centre) (hv : v ≠ .centre) : ¬ Has (insert A v) .centre := by
  intro h
  exact ((ArmMoves.has_insert _ _ _).mp h).elim hc (fun e => hv e.symm)

theorem has_project_insert_off {mask A : VertexSet ell} {aligned : Fin m → Bool}
    {v w : Vertex ell} (hc : ¬ Has A .centre) (hv : v ≠ .centre) :
    Has (project mask aligned (insert A v)) w ↔
      Has (project mask aligned A) w ∨
      (w = v ∧ Has mask v ∧ ¬ Suppressed aligned v) := by
  rw [has_project,has_project,visible_off hc,visible_off (insert_noCentre hc hv),
      ArmMoves.has_insert]
  constructor
  · rintro ⟨hm,hs,hh | rfl⟩
    · exact .inl ⟨hm,hs,hh⟩
    · exact .inr ⟨rfl,hm,hs⟩
  · rintro (⟨hm,hs,hh⟩ | ⟨rfl,hm,hs⟩)
    · exact ⟨hm,hs,.inl hh⟩
    · exact ⟨hm,hs,.inr rfl⟩

theorem project_uncentre_insert_label {mask A : VertexSet ell} {aligned : Fin m → Bool}
    (ha : AllAligned ell aligned) (hc : Has A .centre) {v : Vertex ell}
    (hv : v ≠ .centre) (hm : Has mask v) (hs : ¬ Suppressed aligned v) :
    project mask aligned (insert (uncentre A) v) =
      swapLabel (project mask aligned A) .centre v := by
  apply vertexSet_ext
  intro w
  rw [has_project_insert_off (uncentre_noCentre A) hv, project_uncentre mask ha hc,
      Projection.has_drop, has_swapLabel]
  simp [hm,hs,or_comm]

theorem drop_noCentre {A : VertexSet ell} {v : Vertex ell} (hc : ¬ Has A .centre) :
    ¬ Has (ArmMoves.drop A v) .centre := fun h => hc ((ArmMoves.has_drop _ _ _).mp h).1

theorem project_drop_off (mask : VertexSet ell) {aligned : Fin m → Bool}
    {A : VertexSet ell} (hc : ¬ Has A .centre) (y : Vertex ell) :
    project mask aligned (ArmMoves.drop A y) = Projection.drop (project mask aligned A) y := by
  apply vertexSet_ext
  intro v
  rw [has_project, Projection.has_drop, has_project, visible_off (drop_noCentre hc),
      visible_off hc, ArmMoves.has_drop]
  exact ⟨fun ⟨hm,hs,hA,hv⟩ => ⟨hv,hm,hs,hA⟩, fun ⟨hv,hm,hs,hA⟩ => ⟨hm,hs,hA,hv⟩⟩

theorem centred_decode_arm {aligned : Fin m → Bool} (ha : AllAligned ell aligned)
    {A : VertexSet ell} (hc : Has A .centre) {i : Fin m} {k : Fin (ell i)} {u : Vertex ell}
    (hdu : decode aligned A (.arm i k) = some u) :
    ∃ q : Fin (ell i), u = .arm i q ∧
      (3 ≤ ell i → k.val = 0 → q.val = 1) ∧ (k.val ≠ 0 → q = k) := by
  by_cases h3 : 3 ≤ ell i
  · have hl := And.intro (ha i h3) h3
    by_cases h0 : k.val = 0
    · simp only [decode, dif_pos hl, h0, if_true, show A .centre = true from hc,
        Option.some.injEq] at hdu
      exact ⟨⟨1,by omega⟩,hdu.symm,fun _ _ => rfl,fun hn => False.elim (hn h0)⟩
    · by_cases h1 : k.val = 1
      · simp [decode,hl,h0,h1] at hdu
      · simp only [decode,dif_pos hl,if_neg h0,if_neg h1,Option.some.injEq] at hdu
        exact ⟨k,hdu.symm,fun _ hh => False.elim (h0 hh),fun _ => rfl⟩
  · have hl : ¬ (aligned i = true ∧ 3 ≤ ell i) := fun h => h3 h.2
    simp only [decode, dif_neg hl, Option.some.injEq] at hdu
    exact ⟨k,hdu.symm,fun h _ => False.elim (h3 h),fun _ => rfl⟩

/-- Only the left endpoint remains visible before the marked vertex,
    as in the increasing-order internal erasure. -/
def PrefixErased (mask : VertexSet ell) (i : Fin m) (b : Fin (ell i)) : Prop :=
  ∀ k : Fin (ell i), 0 < k.val → k.val ≤ b.val → ¬ Has mask (.arm i k)

theorem decode_mark_image {mask A : VertexSet ell} {aligned : Fin m → Bool}
    (ha : AllAligned ell aligned) (hc : Has A .centre)
    {i : Fin m} {b : Fin (ell i)} (hb : 0 < b.val) (hy : b.val + 1 < ell i)
    (hpre : PrefixErased mask i b) {v u : Vertex ell}
    (hm : Has mask v) (hv : v ≠ .centre) (hp : v ≠ .arm i (pivot b hy))
    (hdu : decode aligned A v = some u) :
    u ≠ .centre ∧ u ≠ .arm i (pivot b hy) ∧ (armwise (markMotion i b)).f u = v := by
  cases v with
  | centre => exact False.elim (hv rfl)
  | arm j k =>
    obtain ⟨q,rfl,hq0,hqn⟩ := centred_decode_arm ha hc hdu
    refine ⟨(by intro he; cases he), ?_, ?_⟩
    · intro he
      cases he
      by_cases h0 : k.val = 0
      · have hh := hq0 (by omega) h0
        change b.val + 1 = 1 at hh
        omega
      · exact hp (congrArg (Vertex.arm i) (hqn h0).symm)
    · change Vertex.arm j ((markMotion i b j).f q) = .arm j k
      by_cases he : i = j
      · subst j
        rw [markMotion_same]
        apply congrArg (Vertex.arm i)
        apply Fin.ext
        change leftNat 0 b.val q.val = k.val
        by_cases h0 : k.val = 0
        · have hlo : 3 ≤ ell i := by omega
          rw [hq0 hlo h0, h0]
          have hl : 0 < 1 ∧ 1 ≤ b.val := by omega
          simp [leftNat,hl]
        · have hk : b.val + 1 < k.val := by
            have hh : ¬ k.val ≤ b.val := fun h => hpre k (by omega) h hm
            have hne : k.val ≠ b.val + 1 := fun h => hp (congrArg (Vertex.arm i) (Fin.ext h))
            omega
          rw [hqn h0, leftNat, if_neg h0]
          rw [if_neg (show ¬ (0 < k.val ∧ k.val ≤ b.val) from by omega)]
      · rw [markMotion_other b he]
        exact (decode_uncentre_image ha hc hdu hv).2

theorem has_markBase_at_image {A : VertexSet ell} {i : Fin m} {b : Fin (ell i)}
    {hy : b.val + 1 < ell i} {u : Vertex ell}
    (hu : u ≠ .centre) (huy : u ≠ .arm i (pivot b hy)) :
    Has (markBase i b hy A) ((armwise (markMotion i b)).f u) ↔ Has A u := by
  rw [markBase, has_push, ArmMoves.has_drop, ArmMoves.has_drop]
  simp [hu,huy]

theorem markPlace_noPivot {A : VertexSet ell} {i : Fin m} {b : Fin (ell i)}
    {hy : b.val + 1 < ell i} (hb : 0 < b.val) (hA : Independent A)
    (hc : Has A .centre) (hp : Has A (.arm i (pivot b hy))) :
    ¬ Has (markPlace i b hy A) (.arm i (pivot b hy)) :=
  fun h => markPlace_independent hb hA hc hp (markPlace_hasMarker i b hy A) h ⟨rfl,.inl rfl⟩

theorem project_markPlace (mask : VertexSet ell) {aligned : Fin m → Bool}
    (ha : AllAligned ell aligned) (hmc : ¬ Has mask .centre)
    {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i} (hb : 0 < b.val)
    (hpre : PrefixErased mask i b) {A : VertexSet ell}
    (hA : Independent A) (hc : Has A .centre) (hp : Has A (.arm i (pivot b hy))) :
    project mask aligned (markPlace i b hy A) =
      Projection.drop (project mask aligned A) (.arm i (pivot b hy)) := by
  classical
  apply vertexSet_ext
  intro v
  by_cases hmv : Has mask v
  · have hnC : v ≠ .centre := fun he => hmc (he ▸ hmv)
    by_cases hpy : v = .arm i (pivot b hy)
    · subst v
      rw [has_project, visible_off (markPlace_noCentre i b hy A)]
      simp [Projection.has_drop, markPlace_noPivot hb hA hc hp]
    · have hnotMarker : v ≠ .arm i b := fun he => hpre b hb (Nat.le_refl _) (he ▸ hmv)
      by_cases hs : Suppressed aligned v
      · simp [has_project, Projection.has_drop, visible, decode_suppressed (A := A) hs,
            decode_suppressed (A := markPlace i b hy A) hs]
      · obtain ⟨u,hdu⟩ : ∃ u, decode aligned A v = some u := by
          cases v with
          | centre => exact ⟨_,rfl⟩
          | arm j k =>
            by_cases hl : aligned j = true ∧ 3 ≤ ell j
            · have h1 : k.val ≠ 1 := fun h => hs ⟨hl,h⟩
              by_cases h0 : k.val = 0
              · refine ⟨.arm j ⟨1,by have := hl.2; omega⟩,?_⟩
                simp [decode,hl,h0,show A .centre = true from hc]
              · exact ⟨.arm j k, by simp [decode,hl,h0,h1]⟩
            · exact ⟨.arm j k, by simp [decode,hl]⟩
        obtain ⟨hu,huy,he⟩ := decode_mark_image ha hc hb hy hpre hmv hnC hpy hdu
        have hmem := has_markBase_at_image (A := A) hu huy
        rw [he] at hmem
        rw [has_project, Projection.has_drop, has_project, visible_off (markPlace_noCentre i b hy A),
            visible_iff_decode hdu, markPlace, ArmMoves.has_insert, hmem]
        simp [hmv,hs,hpy,hnotMarker]
  · simp [has_project,Projection.has_drop,hmv]

theorem uncentre_long_second_absent {A : VertexSet ell} {i : Fin m}
    (hA : Independent A) (hc : Has A .centre) (h3 : 3 ≤ ell i) :
    ¬ Has (uncentre A) (.arm i ⟨1,by omega⟩) := by
  let k : Fin (ell i) := ⟨0,by omega⟩
  have he : (uncentreTransport ell).f (.arm i k) = .arm i ⟨1,by omega⟩ := by
    change Vertex.arm i ((translateCentredArm ell i).f k) = _
    rw [translateCentredArm,dif_pos h3]
    apply congrArg (Vertex.arm i)
    apply Fin.ext
    rfl
  have hh := uncentreMembership (A := A) (v := .arm i k) (by intro h; cases h)
  rw [he] at hh
  exact fun h => (not_first_with_centre hA hc i (hh.mp h)) rfl

theorem uncentre_short_first_absent {A : VertexSet ell} {i : Fin m}
    (hA : Independent A) (hc : Has A .centre) (h2 : ell i ≤ 2) (hi : 0 < ell i) :
    ¬ Has (uncentre A) (.arm i ⟨0,hi⟩) := by
  let k : Fin (ell i) := ⟨0,hi⟩
  have he : (uncentreTransport ell).f (.arm i k) = .arm i k := by
    change Vertex.arm i ((translateCentredArm ell i).f k) = _
    rw [translateCentredArm,dif_neg (show ¬ 3 ≤ ell i from by omega)]
    rfl
  have hh := uncentreMembership (A := A) (v := .arm i k) (by intro h; cases h)
  rw [he] at hh
  exact fun h => (not_first_with_centre hA hc i (hh.mp h)) rfl

def CentreTarget (i : Fin m) (k : Fin (ell i)) : Prop :=
  (3 ≤ ell i ∧ k.val = 0) ∨ (ell i ≤ 2 ∧ k.val + 1 = ell i)

theorem centreTarget_notSuppressed {i : Fin m} {k : Fin (ell i)}
    (hk : CentreTarget i k) (aligned : Fin m → Bool) :
    ¬ Suppressed aligned (.arm i k) := by
  intro h
  change (aligned i = true ∧ 3 ≤ ell i) ∧ k.val = 1 at h
  obtain ⟨⟨_,hl⟩,h1⟩ := h
  rcases hk with ⟨_,h0⟩ | ⟨h2,_⟩ <;> omega

/-- The canonical centre-to-endpoint shift is legal for every centred
completion of the unchanged source trace: long first site or short leaf. -/
theorem centreTarget_canExtend {mask A : VertexSet ell} {aligned : Fin m → Bool}
    (ha : AllAligned ell aligned) (hA : Independent A) (hc : Has A .centre)
    {i : Fin m} {k : Fin (ell i)} (hk : CentreTarget i k)
    (hm : Has mask (.arm i k)) (hn : ¬ Has (project mask aligned A) (.arm i k)) :
    CanExtend (uncentre A) (.arm i k) := by
  have hv : Vertex.arm i k ≠ .centre := by intro h; cases h
  have hOff := uncentre_noCentre A
  refine ⟨?_, ?_⟩
  · intro h
    have hh := (visible_off hOff).mpr ⟨centreTarget_notSuppressed hk aligned,h⟩
    have hP := (has_project mask aligned (uncentre A) (.arm i k)).mpr ⟨hm,hh⟩
    rw [project_uncentre mask ha hc] at hP
    exact hn ((Projection.has_drop _ _ _).mp hP).2
  · intro u hu he
    cases u with
    | centre => exact hOff hu
    | arm j w =>
      obtain ⟨hj,he⟩ := he
      subst j
      rcases hk with ⟨h3, h0⟩ | ⟨h2, heK⟩
      · have hw : w.val = 1 := by omega
        have hW : w = (⟨1,by omega⟩ : Fin (ell i)) := Fin.ext hw
        exact uncentre_long_second_absent hA hc h3 (hW ▸ hu)
      · have hi : 0 < ell i := by have := k.isLt; omega
        have hw : w.val = 0 := by have := w.isLt; omega
        have hW : w = (⟨0,hi⟩ : Fin (ell i)) := Fin.ext hw
        exact uncentre_short_first_absent hA hc h2 hi (hW ▸ hu)

theorem centreTarget_rank {r : Nat} {mask A : VertexSet ell} {aligned : Fin m → Bool}
    (ha : AllAligned ell aligned) (hA : RankIndependent r A) (hc : Has A .centre)
    {i : Fin m} {k : Fin (ell i)} (hk : CentreTarget i k)
    (hm : Has mask (.arm i k)) (hn : ¬ Has (project mask aligned A) (.arm i k)) :
    RankIndependent r (insert (uncentre A) (.arm i k)) := by
  have he := centreTarget_canExtend ha hA.1 hc hk hm hn
  refine ⟨independent_insert (uncentre_independent hA.1 hc)
    (fun u hu ad => he.2 u hu (edge_symm.mp ad)), ?_⟩
  rw [card_insert he.1, uncentre_card hc, hA.2]

theorem centreTarget_recover {mask A : VertexSet ell} {aligned : Fin m → Bool}
    (ha : AllAligned ell aligned) (hA : Independent A) (hc : Has A .centre)
    {i : Fin m} {k : Fin (ell i)} (hk : CentreTarget i k)
    (hm : Has mask (.arm i k)) (hn : ¬ Has (project mask aligned A) (.arm i k)) :
    ArmMoves.drop (insert (uncentre A) (.arm i k)) (.arm i k) = uncentre A :=
  drop_insert (centreTarget_canExtend ha hA hc hk hm hn).1

def stateSeat (A : VertexSet ell) : Nat := if A .centre then 1 else 0

def firstLabel (i : Fin m) (hi : 0 < ell i) : Vertex ell := .arm i ⟨0,hi⟩

theorem stateSeat_lt {i : Fin m} {b : Fin (ell i)} (hb : 2 ≤ b.val)
    (A : VertexSet ell) : stateSeat A < b.val := by
  unfold stateSeat
  split <;> omega

/-- State-preserving right rotation on one arm. The represented left
endpoint is at position zero or one, depending on the centre state. -/
def rightStage (i : Fin m) (b : Fin (ell i)) (hb : 2 ≤ b.val) (A : VertexSet ell) :
    VertexSet ell :=
  slideRight i (stateSeat A) b (Nat.le_of_lt (stateSeat_lt hb A)) A

@[simp] theorem rightStage_centre (i : Fin m) (b : Fin (ell i))
    (hb : 2 ≤ b.val) (A : VertexSet ell) : rightStage i b hb A .centre = A .centre := rfl

theorem decode_firstLabel {aligned : Fin m → Bool} {A : VertexSet ell} {i : Fin m}
    (hla : aligned i = true) (h3 : 3 ≤ ell i) :
    decode aligned A (firstLabel i (by omega)) =
      some (.arm i ⟨stateSeat A, by unfold stateSeat; split <;> omega⟩) := by
  simp [decode,firstLabel,hla,h3,stateSeat]

theorem rightStage_injective (i : Fin m) (b : Fin (ell i)) (hb : 2 ≤ b.val)
    {A B : VertexSet ell} (he : rightStage i b hb A = rightStage i b hb B) : A = B := by
  have hc' := congrArg (fun (C : VertexSet ell) => C .centre) he
  have hc : A .centre = B .centre := hc'
  have hS : stateSeat A = stateSeat B := by simp [stateSeat,hc]
  have hSeg : segment (stateSeat A) b (Nat.le_of_lt (stateSeat_lt hb A)) =
      segment (stateSeat B) b (Nat.le_of_lt (stateSeat_lt hb B)) := by
    apply PairSeat.Bijection.ext_pair
    · funext k
      apply Fin.ext
      change rightNat (stateSeat A) b.val k.val = rightNat (stateSeat B) b.val k.val
      rw [hS]
    · funext k
      apply Fin.ext
      change leftNat (stateSeat A) b.val k.val = leftNat (stateSeat B) b.val k.val
      rw [hS]
  unfold rightStage slideRight at he
  rw [← hSeg] at he
  have hi := congrArg (push (armwise (inArm i (segment (stateSeat A) b
    (Nat.le_of_lt (stateSeat_lt hb A))))).symm) he
  simpa only [push_inverse] using hi

theorem decode_centre_congr {aligned : Fin m → Bool} {A B : VertexSet ell}
    (hc : A .centre = B .centre) (v : Vertex ell) :
    decode aligned A v = decode aligned B v := by
  cases v with
  | centre => rfl
  | arm i k =>
    by_cases hL : aligned i = true ∧ 3 ≤ ell i
    · by_cases h0 : k.val = 0
      · simp only [decode, dif_pos hL, h0, if_true]
        apply congrArg some
        apply congrArg (Vertex.arm i)
        apply Fin.ext
        change (if A .centre then 1 else 0) = (if B .centre then 1 else 0)
        rw [hc]
      · simp [decode,hL,h0]
    · simp [decode,hL]

theorem rightStage_rank {r : Nat} {mask A : VertexSet ell} {aligned : Fin m → Bool}
    {i : Fin m} {b : Fin (ell i)} (hb : 2 ≤ b.val) (ha : AllAligned ell aligned)
    (hA : RankIndependent r A) (hy : Has A (.arm i b))
    (hfirstMask : Has mask (firstLabel i (by have := b.isLt; omega)))
    (hn : ¬ Has (project mask aligned A) (firstLabel i (by have := b.isLt; omega))) :
    RankIndependent r (rightStage i b hb A) := by
  have h3 : 3 ≤ ell i := by have := b.isLt; omega
  have hclose : ¬ Has A (.arm i ⟨stateSeat A,by have := stateSeat_lt hb A; have := b.isLt; omega⟩) :=
    fun h => hn ((has_project _ _ _ _).mpr ⟨hfirstMask,
      (visible_iff_decode (decode_firstLabel (ha i h3) h3)).mpr h⟩)
  apply slideRight_rank (stateSeat_lt hb A) hA hy
  · intro k hk
    refine ⟨?_, ?_⟩
    · intro hh
      have he : k = (⟨stateSeat A, by have := stateSeat_lt hb A; have := b.isLt; omega⟩ :
          Fin (ell i)) := Fin.ext hh
      exact hclose (he ▸ hk)
    · intro hh
      by_cases hC : Has A .centre
      · have h1 : stateSeat A = 1 := by simp [stateSeat,show A .centre = true from hC]
        exact not_first_with_centre hA.1 hC i hk (by omega)
      · have h0 : stateSeat A = 0 := by simp [stateSeat,eq_true_or_false hC]
        omega
  · intro hc
    simp [stateSeat,show A .centre = true from hc]

theorem rightStage_noPivot {A : VertexSet ell} {i : Fin m} {b : Fin (ell i)}
    (hb : 2 ≤ b.val) (hA : Independent A) (hy : Has A (.arm i b)) :
    ¬ Has (rightStage i b hb A) (.arm i b) := by
  let a := stateSeat A
  let p : Fin (ell i) := ⟨b.val-1, by have := b.isLt; omega⟩
  let e := armwise (inArm i (segment a b (Nat.le_of_lt (stateSeat_lt hb A))))
  have he : e.f (.arm i p) = .arm i b := by
    change Vertex.arm i ((inArm i (segment a b _) i).f p) = _
    rw [inArm_same]
    apply congrArg (Vertex.arm i)
    apply Fin.ext
    have hseat : a ≤ 1 := by
      change stateSeat A ≤ 1
      unfold stateSeat
      split <;> omega
    change rightNat a b.val (b.val-1) = b.val
    rw [rightNat, if_neg (by omega), if_pos (by omega)]
    omega
  have hmem := has_push e A (.arm i p)
  rw [he] at hmem
  intro h
  exact hA (hmem.mp h) hy ⟨rfl,.inl (by change b.val-1+1=b.val; omega)⟩

theorem project_rightStage {r : Nat} {mask A : VertexSet ell} {aligned : Fin m → Bool}
    {i : Fin m} {b : Fin (ell i)} (hb : 2 ≤ b.val) (ha : AllAligned ell aligned)
    (hA : RankIndependent r A) (hy : Has A (.arm i b))
    (hfirstMask : Has mask (firstLabel i (by have := b.isLt; omega)))
    (hprefix : ∀ k : Fin (ell i), 0 < k.val → k.val < b.val → ¬ Has mask (.arm i k)) :
    project mask aligned (rightStage i b hb A) =
      swapLabel (project mask aligned A) (.arm i b) (firstLabel i (by have := b.isLt; omega)) := by
  classical
  have h3 : 3 ≤ ell i := by have := b.isLt; omega
  let a := stateSeat A
  let z : Vertex ell := firstLabel i (by omega)
  let e := armwise (inArm i (segment a b (Nat.le_of_lt (stateSeat_lt hb A))))
  have ha0 : aligned i = true := ha i h3
  have hd0 := decode_firstLabel (A := A) ha0 h3
  have hcen : rightStage i b hb A .centre = A .centre := rfl
  have hdc := decode_centre_congr (aligned := aligned) hcen
  have hfix (v : Vertex ell) (hm : Has mask v) (hz : v ≠ z) (hp : v ≠ .arm i b)
      (u : Vertex ell) (hdu : decode aligned A v = some u) : e.f u = u := by
    cases v with
    | centre =>
      change some Vertex.centre = some u at hdu
      cases hdu
      rfl
    | arm j k =>
      have hU : ∃ t : Fin (ell j), u = .arm j t := by
        by_cases hL : aligned j = true ∧ 3 ≤ ell j
        · by_cases h0 : k.val = 0
          · simp only [decode,dif_pos hL,h0,if_true,Option.some.injEq] at hdu
            exact ⟨_,hdu.symm⟩
          · by_cases h1 : k.val = 1
            · simp [decode,hL,h0,h1] at hdu
            · simp only [decode,dif_pos hL,if_neg h0,if_neg h1,Option.some.injEq] at hdu
              exact ⟨_,hdu.symm⟩
        · simp only [decode,dif_neg hL,Option.some.injEq] at hdu
          exact ⟨_,hdu.symm⟩
      obtain ⟨t,rfl⟩ := hU
      change Vertex.arm j ((inArm i (segment a b _) j).f t) = .arm j t
      by_cases hj : i = j
      · subst j
        rw [inArm_same]
        have h0 : k.val ≠ 0 := fun h =>
          hz (congrArg (Vertex.arm i) (Fin.ext h))
        have hne : k.val ≠ b.val := fun h => hp (congrArg (Vertex.arm i) (Fin.ext h))
        have hgt : b.val < k.val := by
          by_cases h : k.val < b.val
          · exact False.elim (hprefix k (by omega) h hm)
          · omega
        have h1 : k.val ≠ 1 := by omega
        have hL : aligned i = true ∧ 3 ≤ ell i := ⟨ha0,h3⟩
        simp only [decode,dif_pos hL,if_neg h0,if_neg h1,Option.some.injEq] at hdu
        cases hdu
        apply congrArg (Vertex.arm i)
        apply Fin.ext
        change rightNat a b.val k.val = k.val
        rw [rightNat, if_neg hne,if_neg (by omega)]
      · rw [inArm_other _ hj]
        rfl
  apply vertexSet_ext
  intro v
  change Has (project mask aligned (rightStage i b hb A)) v ↔
    Has (swapLabel (project mask aligned A) (.arm i b) z) v
  by_cases hz : v = z
  · rw [hz, has_project, has_swapLabel, visible_iff_decode ((hdc z).trans hd0)]
    have hsel := slideRight_trace_endpoint (Nat.le_of_lt (stateSeat_lt hb A)) hy
    exact iff_of_true ⟨hfirstMask,hsel⟩ (.inl rfl)
  · by_cases hp : v = .arm i b
    · subst v
      have h0 : b.val ≠ 0 := by omega
      have h1 : b.val ≠ 1 := by omega
      have hL := And.intro ha0 h3
      rw [has_project,has_swapLabel,visible_iff_decode (show decode aligned (rightStage i b hb A) (.arm i b) =
        some (.arm i b) from by simp [decode,hL,h0,h1])]
      simp [hz,rightStage_noPivot hb hA.1 hy]
    · by_cases hm : Has mask v
      · rw [has_project,has_swapLabel,has_project]
        simp only [hm, hz, hp, not_false_eq_true, true_and, or_false, false_or]
        unfold visible
        rw [hdc v]
        constructor
        · rintro ⟨u,hdu,hu⟩
          refine ⟨hp,u,hdu,?_⟩
          have hmem := has_push e A u
          rw [hfix v hm hz hp u hdu] at hmem
          exact hmem.mp hu
        · rintro ⟨_,u,hdu,hu⟩
          refine ⟨u,hdu,?_⟩
          have hmem := has_push e A u
          rw [hfix v hm hz hp u hdu] at hmem
          exact hmem.mpr hu
      · simp [has_project,has_swapLabel,hm,hz]

end General.StageMoves

