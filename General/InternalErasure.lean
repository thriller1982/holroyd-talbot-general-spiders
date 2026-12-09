module

/- SPDX-License-Identifier: MIT -/
public import General.StageMoves
public import General.CandidateReplacement

@[expose] public section

namespace General.InternalErasure

open PairSeat WeightedErasure StageMoves Replacement
open Projection (project has_project visible_iff_decode swapLabel has_swapLabel swapLabel_inj
  objectList mem_objectList objectList_nodup)
open ArmMoves (pivot insert markPlace markPlace_card markPlace_hasMarker markPlace_independent
  markPlace_noCentre recoverMark recoverMark_markPlace independent_drop card_drop insert_drop
  has_insert)

variable {m : Nat} {ell : Fin m → Nat}

private theorem pivot_decode {i : Fin m} {k : Fin (ell i)} (h : 2 ≤ k.val)
    (aligned : Fin m → Bool) (A : VertexSet ell) :
    Projection.decode aligned A (.arm i k) = some (.arm i k) := by
  by_cases hL : aligned i = true ∧ 3 ≤ ell i
  · have h0 : k.val ≠ 0 := by omega
    have h1 : k.val ≠ 1 := by omega
    simp [Projection.decode,hL,h0,h1]
  · simp [Projection.decode,hL]

theorem actual_pivot_of_project {mask A : VertexSet ell} {aligned : Fin m → Bool}
    {i : Fin m} {k : Fin (ell i)} (hk : 2 ≤ k.val)
    (h : Has (project mask aligned A) (.arm i k)) : Has A (.arm i k) :=
  (visible_iff_decode (pivot_decode hk aligned A)).mp ((has_project _ _ _ _).mp h).2

private theorem drop_canExtend {A : VertexSet ell} {y : Vertex ell} (hA : Independent A)
    (hy : Has A y) : CanExtend (ArmMoves.drop A y) y := by
  refine ⟨by simp [ArmMoves.has_drop], fun u hu he => ?_⟩
  exact hA ((ArmMoves.has_drop _ _ _).mp hu).1 hy he

theorem internal_mass {r : Nat} {mask P : VertexSet ell} {aligned : Fin m → Bool}
    {i : Fin m} {k : Fin (ell i)} (hk : 2 ≤ k.val) (hal : AllAligned ell aligned)
    (hz : Has mask (firstLabel i (by have := k.isLt; omega)))
    (hprefix : ∀ t : Fin (ell i), 0 < t.val → t.val < k.val → ¬ Has mask (.arm i t))
    (hP : Has P (.arm i k) ∧ ¬ Has P (firstLabel i (by have := k.isLt; omega))) :
    completionWeight (objectList ell r) (project mask aligned) P ≤
      completionWeight (objectList ell r) (project mask aligned)
        (swapLabel P (.arm i k) (firstLabel i (by have := k.isLt; omega))) := by
  let L := select (objectList ell r) (fun A => project mask aligned A = P)
  let f := rightStage i k hk
  let U := select (objectList ell r) (fun A => project mask aligned A =
    swapLabel P (.arm i k) (firstLabel i (by have := k.isLt; omega)))
  rw [completionWeight, completionWeight, count_length, count_length]
  change L.length ≤ U.length
  rw [← List.length_map f]
  apply length_le_of_subset (nodup_map_on f (nodup_select (objectList_nodup ell r) _)
    (fun _ _ _ _ he => rightStage_injective i k hk he))
  intro B hB
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
  obtain ⟨ho,he⟩ := mem_select.mp hA
  have hr := mem_objectList.mp ho
  have hy : Has A (.arm i k) := actual_pivot_of_project hk (he.symm ▸ hP.1)
  have hn : ¬ Has (project mask aligned A) (firstLabel i (by have := k.isLt; omega)) :=
    fun h => hP.2 (he ▸ h)
  exact mem_select.mpr ⟨mem_objectList.mpr (rightStage_rank hk hal hr hy hz hn), by
    rw [show f A = rightStage i k hk A from rfl, project_rightStage hk hal hr hy hz hprefix, he]⟩

private noncomputable def rival (F : List (VertexSet ell)) (y : Vertex ell)
    (P : VertexSet ell) : VertexSet ell := by
  classical
  exact if h : ∃ B ∈ F, ¬ Related Has (Projection.drop P y) (Projection.drop B y)
    then Classical.choose h else P

private theorem rival_spec {F : List (VertexSet ell)} {y : Vertex ell} {P : VertexSet ell}
    (h : ∃ B ∈ F, ¬ Related Has (Projection.drop P y) (Projection.drop B y)) :
    rival F y P ∈ F ∧ ¬ Related Has (Projection.drop P y) (Projection.drop (rival F y P) y) := by
  classical
  simp only [rival, dif_pos h]
  exact Classical.choose_spec h

private theorem conflict_on_pivot {P Q : VertexSet ell} {y : Vertex ell}
    (hs : Related Has P Q)
    (hn : ¬ Related Has (Projection.drop P y) (Projection.drop Q y)) :
    Has P y ∧ Has Q y := by
  obtain ⟨v,hv1,hv2⟩ := hs
  have he : v = y := Classical.byContradiction fun h => hn
    ⟨v, (Projection.has_drop _ _ _).mpr ⟨h,hv1⟩, (Projection.has_drop _ _ _).mpr ⟨h,hv2⟩⟩
  exact ⟨he ▸ hv1,he ▸ hv2⟩

private theorem replacement_trace {mask A D B : VertexSet ell} {aligned : Fin m → Bool}
    {y v : Vertex ell} {bans : List (Vertex ell)}
    (hD : ¬ Has D .centre) (he : project mask aligned D = Projection.drop (project mask aligned A) y)
    (hv : v ∈ choices D (Projection.drop B y) bans) (hny : v ≠ y)
    (hrel : ¬ Related Has (Projection.drop (project mask aligned A) y) (Projection.drop B y)) :
    ¬ Has (project mask aligned (insert D v)) y ∧
      (∀ w, Has (Projection.drop (project mask aligned A) y) w →
        Has (project mask aligned (insert D v)) w) ∧
      ¬ Related Has (project mask aligned (insert D v)) B := by
  have hf (w : Vertex ell) := has_project_insert_off (mask := mask) (aligned := aligned)
    (v := v) (w := w) hD (choice_is_arm hv).1
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rcases (hf y).mp h with old | added
    · rw [he, Projection.has_drop] at old
      exact old.1 rfl
    · exact hny added.1.symm
  · intro w hw
    exact (hf w).mpr (.inl (he.symm ▸ hw))
  · rintro ⟨w,hw,hB⟩
    rcases (hf w).mp hw with old | added
    · rw [he] at old
      have hn := ((Projection.has_drop _ _ _).mp old).1
      exact hrel ⟨w,old,(Projection.has_drop _ _ _).mpr ⟨hn,hB⟩⟩
    · obtain ⟨rfl,_,_⟩ := added
      exact (mem_choices.mp hv).2.1 ((Projection.has_drop _ _ _).mpr ⟨hny,hB⟩)

private noncomputable def sourceBase (i : Fin m) (b : Fin (ell i)) (hy : b.val + 1 < ell i)
    (A : VertexSet ell) : VertexSet ell :=
  if A .centre then markPlace i b hy A
  else ArmMoves.drop A (.arm i (pivot b hy))

private def sourceBans (i : Fin m) (b : Fin (ell i)) (hy : b.val + 1 < ell i)
    (A : VertexSet ell) : List (Vertex ell) :=
  if A .centre then [] else [.arm i (pivot b hy), .arm i b]

private theorem true_of_centre {A : VertexSet ell} (h : A .centre = true) :
    Has A .centre := h

private theorem off_of_false {A : VertexSet ell} (h : A .centre = false) :
    ¬ Has A .centre := by
  intro h'
  rw [show A .centre = true from h'] at h
  cases h

private theorem eq_false_of_not_true {a : Bool} (h : ¬ a = true) : a = false := by
  cases a with
  | false => rfl
  | true => exact False.elim (h rfl)

private theorem false_of_off {A : VertexSet ell} (h : ¬ Has A .centre) :
    A .centre = false := by
  cases hc : A .centre with
  | false => rfl
  | true => exact False.elim (h hc)

private theorem sourceBase_good {r : Nat} {mask A : VertexSet ell} {aligned : Fin m → Bool}
    {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i} (hb : 0 < b.val)
    (hal : AllAligned ell aligned) (hmc : ¬ Has mask .centre)
    (hp : PrefixErased mask i b) (hA : RankIndependent r A)
    (hAy : Has A (.arm i (pivot b hy))) :
    let D := sourceBase i b hy A
    Independent D ∧ card D = r - 1 ∧ ¬ Has D .centre ∧
      project mask aligned D = Projection.drop (project mask aligned A) (.arm i (pivot b hy)) := by
  cases hc : A .centre with
  | false =>
    have ho := off_of_false hc
    have hcard := card_drop hAy
    rw [hA.2] at hcard
    simp only [sourceBase,hc,Bool.false_eq_true,if_false]
    exact ⟨independent_drop hA.1,by omega,drop_noCentre ho,project_drop_off mask ho _⟩
  | true =>
    have hc' := true_of_centre hc
    have hcard := markPlace_card hb hA.1 hc' hAy
    rw [hA.2] at hcard
    simp only [sourceBase,hc,if_true]
    exact ⟨markPlace_independent hb hA.1 hc' hAy,by omega,markPlace_noCentre i b hy A,
      project_markPlace mask hal hmc hb hp hA.1 hc' hAy⟩

private theorem sourceBase_recover {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i}
    (hb : 0 < b.val) {A B : VertexSet ell} (hA : Independent A) (hB : Independent B)
    (ha : Has A (.arm i (pivot b hy))) (hb' : Has B (.arm i (pivot b hy)))
    (hc : A .centre = B .centre) (he : sourceBase i b hy A = sourceBase i b hy B) :
    A = B := by
  cases hk : A .centre with
  | false =>
    have hl := hc.symm.trans hk
    simp only [sourceBase,hk,hl,Bool.false_eq_true,if_false] at he
    have hr := congrArg (fun D => insert D (.arm i (pivot b hy))) he
    simpa only [insert_drop ha, insert_drop hb'] using hr
  | true =>
    have hl := hc.symm.trans hk
    simp only [sourceBase,hk,hl,if_true] at he
    have hr := congrArg (recoverMark i b hy) he
    simpa only [recoverMark_markPlace hb hA hk ha, recoverMark_markPlace hb hB hl hb'] using hr

private theorem choice_for_source {A bad : VertexSet ell}
    {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i}
    (hA : Independent A) (hAy : Has A (.arm i (pivot b hy))) {v : Vertex ell}
    (hv : v ∈ choices (sourceBase i b hy A) bad (sourceBans i b hy A)) :
    v ≠ .arm i (pivot b hy) ∧
      (insert (sourceBase i b hy A) v) (.arm i b) = A .centre ∧ v ≠ .arm i b := by
  cases hc : A .centre with
  | false =>
    have h := (mem_choices.mp hv).2.2
    have hny : v ≠ .arm i (pivot b hy) := by
      intro he; subst v; apply h; simp [sourceBans,hc]
    have hnw : v ≠ .arm i b := by
      intro he; subst v; apply h; simp [sourceBans,hc]
    refine ⟨hny,eq_false_of_not_true ?_,hnw⟩
    intro ht
    rcases (has_insert _ _ _).mp ht with hD | he
    · have hBB : Has (ArmMoves.drop A (.arm i (pivot b hy))) (.arm i b) := by
        simpa [sourceBase,hc] using hD
      exact hA ((ArmMoves.has_drop _ _ _).mp hBB).1 hAy ⟨rfl,.inl rfl⟩
    · exact hnw he.symm
  | true =>
    have hw : Has (sourceBase i b hy A) (.arm i b) := by
      simpa [sourceBase,hc] using markPlace_hasMarker i b hy A
    have hExt := (choice_is_arm hv).2
    have hny : v ≠ .arm i (pivot b hy) := by
      intro he
      subst v
      exact hExt.2 _ hw ⟨rfl,.inl rfl⟩
    exact ⟨hny,(has_insert _ _ _).mpr (.inl hw), fun he => hExt.1 (he.symm ▸ hw)⟩

private theorem count_select_eq_of_imp {α : Type} (L : List α) (p q : α → Prop)
    (h : ∀ a ∈ L, q a → p a) :
    count L q = count (select L p) q := by
  classical
  unfold count
  rw [total_select]
  apply total_congr_on
  intro a ha
  by_cases hq : q a
  · simp [indicator,hq,h a ha hq]
  · simp [indicator,hq]

/-- One complete internal-label erasure for the actual arbitrary-arm graph.
    The two streams are separated by a physical marker: absent off-centre
    and present on-centre. Their column budgets are respectively r and r−1. -/
theorem internal_stage {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InRange ell r) (hr2 : 2 ≤ r) (mask : VertexSet ell)
    {aligned : Fin m → Bool} (hal : AllAligned ell aligned) (hmc : ¬ Has mask .centre)
    (i : Fin m) (b : Fin (ell i)) (hb : 0 < b.val) (hy : b.val + 1 < ell i)
    (hpre : PrefixErased mask i b) (hz : Has mask (firstLabel i (hl i))) :
    CompletionDominates (objectList ell r) Has (project mask aligned)
      (project (Projection.drop mask (.arm i (pivot b hy))) aligned) := by
  classical
  let y : Vertex ell := .arm i (pivot b hy)
  let w : Vertex ell := .arm i b
  let z : Vertex ell := firstLabel i (hl i)
  let p := project mask aligned
  let O := objectList ell r
  let E := fun P : VertexSet ell => Has P y ∧ ¬ Has P z
  have hyz : y ≠ z := by
    intro e
    have he := (congrArg (fun V : Vertex ell => match V with | .centre => 0 | .arm _ k => k.val) e)
    change b.val + 1 = 0 at he
    omega
  have hy2 : 2 ≤ (pivot b hy).val := by change 2 ≤ b.val + 1; omega
  have hprefix2 (k : Fin (ell i)) (hk : 0 < k.val) (hb' : k.val < (pivot b hy).val) :
      ¬ Has mask (.arm i k) :=
    hpre k hk (by change k.val < b.val + 1 at hb'; omega)
  intro G hG
  have hh := erase_completion_stage (vertexSets ell) O p Has y z hyz E
    (fun P => swapLabel P y z) (fun P => Projection.drop P y)
    (fun _ => Iff.rfl) (fun P _ => has_swapLabel P y z)
    (fun _ _ h1 h2 he => swapLabel_inj hyz h1 h2 he)
    (fun P v => Projection.has_drop P y v)
    (fun _ he _ => internal_mass hy2 hal hz hprefix2 he)
    (by
      intro F hF _ s
      let X := select F (fun A => (∃ B ∈ F,
        ¬ Related Has (Projection.drop A y) (Projection.drop B y)) ∧ labelColour Has z A = s)
      let S := select O (fun A => p A ∈ X)
      let base := sourceBase i b hy
      let bans := sourceBans i b hy
      let bad := fun A => Projection.drop (rival F y (p A)) y
      let next := fun A T => edgeByChoice (base A) (bad A) (bans A) T
      have hSrc (A : VertexSet ell) (hA : A ∈ S) :
          RankIndependent r A ∧ p A ∈ X ∧
          rival F y (p A) ∈ F ∧ ¬ Related Has (Projection.drop (p A) y) (bad A) := by
        obtain ⟨hO,hX⟩ := mem_select.mp hA
        obtain ⟨hF',hmX,_⟩ := mem_select.mp hX
        exact ⟨mem_objectList.mp hO,hX,rival_spec hmX⟩
      have hY (A : VertexSet ell) (hA : A ∈ S) :
          Has (p A) y ∧ Has (rival F y (p A)) y := by
        obtain ⟨_,hX,hF',hc⟩ := hSrc A hA
        exact conflict_on_pivot (hF.1.2.2 _ (mem_select.mp hX).1 _ hF') hc
      have hActual (A : VertexSet ell) (hA : A ∈ S) : Has A y :=
        actual_pivot_of_project hy2 (hY A hA).1
      have hBase (A : VertexSet ell) (hA : A ∈ S) :
          Independent (base A) ∧ card (base A) = r - 1 ∧ ¬ Has (base A) .centre ∧
            p (base A) = Projection.drop (p A) y :=
        sourceBase_good hb hal hmc hpre (hSrc A hA).1 (hActual A hA)
      have hBad (A : VertexSet ell) (hA : A ∈ S) : card (bad A) ≤ r - 1 :=
        forbidden_card (hY A hA).2 (hF.1.2.1 _ (hSrc A hA).2.2.1).2
      have hroute (A : VertexSet ell) (hA : A ∈ S) (T : VertexSet ell)
          (hAT : next A T) : A .centre = T w := by
        obtain ⟨v,hv,rfl⟩ := hAT
        exact (choice_for_source (hSrc A hA).1.1 (hActual A hA) hv).2.1.symm
      have hRow (A : VertexSet ell) (hA : A ∈ S) :
          (if A .centre then r-1 else r) ≤ count O (next A) := by
        have hvalid : ∀ v ∈ choices (base A) (bad A) (bans A), insert (base A) v ∈ O :=
          fun v hv => mem_objectList.mpr (choice_insert_rank hv hr.1 (hBase A hA).1 (hBase A hA).2.1)
        apply Nat.le_trans ?_ (row_of_choices O (base A) (bad A) (bans A) hvalid)
        cases hc : A .centre with
        | false =>
          have ha : CanExtend (ArmMoves.drop A y) y :=
            drop_canExtend (hSrc A hA).1.1 (hActual A hA)
          have he : base A = ArmMoves.drop A y := by simp [base,sourceBase,hc,y]
          have hcount := enough_after_marked_drop hm hl hr (hBase A hA).2.2.1
            (hBase A hA).2.1 (show CanExtend (base A) y from he.symm ▸ ha)
          simpa [bans,sourceBans,hc,y,w] using
            (good_marked_insertions (y := y) (w := w) (hBad A hA) hcount)
        | true =>
          have hcount := enough_after_drop hm hl hr (hBase A hA).2.2.1 (hBase A hA).2.1
          have hg := good_insertions hr.1 (hBad A hA) hcount
          simp only [hc,if_true,bans,sourceBans]
          exact Nat.le_trans (by omega) hg
      have hCol (T : VertexSet ell) (hT : T ∈ O) :
          count S (fun A => next A T) ≤ (if T w then r-1 else r) := by
        let R := select S (fun A => A .centre = T w)
        rw [count_select_eq_of_imp S (fun A => A .centre = T w) (fun A => next A T)
          (fun A hA h => hroute A hA T h)]
        have hrec (A : VertexSet ell) (hA : A ∈ R) (B : VertexSet ell) (hB : B ∈ R)
            (he : base A = base B) : A = B :=
          sourceBase_recover hb (hSrc A (mem_select.mp hA).1).1.1 (hSrc B (mem_select.mp hB).1).1.1
            (hActual A (mem_select.mp hA).1) (hActual B (mem_select.mp hB).1)
            ((mem_select.mp hA).2.trans (mem_select.mp hB).2.symm) he
        have hRn : R.Nodup := nodup_select (nodup_select (objectList_nodup ell r) _) _
        have hcard := (mem_objectList.mp hT).2
        change count R (fun A => next A T) ≤ (if T w then r-1 else r)
        by_cases ht : T w = true
        · rw [if_pos ht]
          have hcol := column_of_choices R hRn base bad bans T
            (select (vertices ell).items (Has (Projection.drop T w))) hrec (fun A hA v hv he =>
              mem_select.mpr ⟨(vertices ell).full v, (Projection.has_drop _ _ _).mpr
                ⟨(choice_for_source (hSrc A (mem_select.mp hA).1).1.1
                  (hActual A (mem_select.mp hA).1) hv).2.2, inserted_in_target he⟩⟩)
          have hch := charge_missing (w := w) (T := T) ht
          have hlen : (select (vertices ell).items (Has (Projection.drop T w))).length ≤ r - 1 := by omega
          exact Nat.le_trans hcol hlen
        · rw [if_neg ht]
          have hcol := column_of_choices R hRn base bad bans T
            (select (vertices ell).items (Has T)) hrec (fun _ _ _ _ he =>
              mem_select.mpr ⟨(vertices ell).full _, inserted_in_target he⟩)
          rwa [charge_full,hcard] at hcol
      obtain ⟨T, hnT, hcard, hgeom⟩ := marked_incidence_targets S O
        (objectList_nodup ell r) next (fun A => A .centre) (fun B => B w)
        r (r-1) (by omega) (by omega) hRow hCol
        (fun A hA B _ h => hroute A hA B h)
      refine ⟨T,hnT,fun B hB => (hgeom B hB).1,hcard,?_⟩
      intro B hB
      obtain ⟨_,A,hA,v,hv,rfl⟩ := hgeom B hB
      have hG := replacement_trace (hBase A hA).2.2.1 (hBase A hA).2.2.2 hv
        (choice_for_source (hSrc A hA).1.1 (hActual A hA) hv).1 (hSrc A hA).2.2.2
      exact ⟨hG.1, p A,(hSrc A hA).2.1,hG.2.1,
        rival F y (p A),(hSrc A hA).2.2.1,(hSrc A hA).2.2.2,hG.2.2⟩) hG
  have he : project (Projection.drop mask y) aligned = fun a => Projection.drop (p a) y :=
    funext (fun a => Projection.drop_project mask aligned a y)
  change ∃ H, WeightedGood (Related Has) (fun _ => True)
    (completionWeight O (project (Projection.drop mask y) aligned)) H ∧
    total G (completionWeight O p) ≤ total H (completionWeight O (project (Projection.drop mask y) aligned))
  rw [he]
  exact hh

#print axioms internal_stage

end General.InternalErasure

