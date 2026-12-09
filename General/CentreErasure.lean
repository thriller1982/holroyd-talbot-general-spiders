module


/- SPDX-License-Identifier: MIT -/
public import General.CandidateReplacement
public import General.StageMoves

@[expose] public section

namespace General.CentreErasure

open PairSeat WeightedErasure Projection StageMoves Replacement
open ArmMoves (uncentre uncentre_card uncentre_noCentre uncentre_independent uncentre_injective insert)

variable {m : Nat} {ell : Fin m → Nat}

theorem centre_trace_iff (mask : VertexSet ell) (aligned : Fin m → Bool)
    (A : VertexSet ell) :
    Has (project mask aligned A) .centre ↔ Has mask .centre ∧ Has A .centre := by
  rw [has_project, visible_iff_decode (show decode aligned A .centre = some .centre from rfl)]

/-- Rank completions with the centre label can be shifted to a retained
    canonical endpoint, without reducing the exact old completion weight. -/
theorem centre_swap_weight {r : Nat} {mask P : VertexSet ell} {aligned : Fin m → Bool}
    (ha : AllAligned ell aligned) {i : Fin m} {k : Fin (ell i)}
    (hk : CentreTarget i k) (hm : Has mask (.arm i k))
    (hP : Has P .centre ∧ ¬ Has P (.arm i k)) :
    completionWeight (objectList ell r) (project mask aligned) P ≤
      completionWeight (objectList ell r) (project mask aligned) (swapLabel P .centre (.arm i k)) := by
  let L := select (objectList ell r) (fun A => project mask aligned A = P)
  let f := fun A => insert (uncentre A) (.arm i k)
  have old {A : VertexSet ell} (hA : A ∈ L) :
      RankIndependent r A ∧ project mask aligned A = P ∧ Has A .centre ∧
        ¬ Has (project mask aligned A) (.arm i k) := by
    obtain ⟨hAr,hAe⟩ := mem_select.mp hA
    exact ⟨mem_objectList.mp hAr,hAe,
      (centre_trace_iff _ _ _ |>.mp (hAe.symm ▸ hP.1)).2, hAe ▸ hP.2⟩
  have hn : L.Nodup := nodup_select (objectList_nodup ell r) _
  have hv : (.arm i k : Vertex ell) ≠ .centre := by intro h; cases h
  rw [completionWeight, completionWeight, count_length, count_length]
  change L.length ≤ _
  rw [← List.length_map f]
  apply length_le_of_subset (nodup_map_on f hn ?_)
  · intro T hT
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hT
    obtain ⟨hAr,hAe,hAc,hAn⟩ := old hA
    exact mem_select.mpr
      ⟨mem_objectList.mpr (centreTarget_rank ha hAr hAc hk hm hAn), by
        change project mask aligned (insert (uncentre A) (.arm i k)) = _
        rw [project_uncentre_insert_label ha hAc hv hm (centreTarget_notSuppressed hk aligned),hAe]⟩
  · intro A hA B hB he
    obtain ⟨hAr,_,hAc,hAn⟩ := old hA
    obtain ⟨hBr,_,hBc,hBn⟩ := old hB
    apply uncentre_injective hAc hBc
    exact (centreTarget_recover ha hAr.1 hAc hk hm hAn).symm.trans
      ((congrArg (fun T => ArmMoves.drop T (.arm i k)) he).trans
      (centreTarget_recover ha hBr.1 hBc hk hm hBn))

/-- If two genuinely intersecting traces cease to meet after centre
    removal, their only common old label was the centre. -/
theorem both_centre_of_conflict {P Q : VertexSet ell}
    (h : Related Has P Q)
    (hb : ¬ Related Has (Projection.drop P .centre) (Projection.drop Q .centre)) :
    Has P .centre ∧ Has Q .centre := by
  obtain ⟨v,hvP,hvQ⟩ := h
  by_cases hv : v = .centre
  · exact ⟨hv ▸ hvP,hv ▸ hvQ⟩
  · exact (hb ⟨v,(Projection.has_drop _ _ _).mpr ⟨hv,hvP⟩,
      (Projection.has_drop _ _ _).mpr ⟨hv,hvQ⟩⟩).elim

/-- §3, centre erasure after all long arms have been aligned. The
    destination must be one retained canonical endpoint (long first
    label or short leaf). No geometric/rank hypotheses beyond these
    phase conditions and the actual Holroyd–Talbot interval are used. -/
theorem erase_centre {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i) (hr : InRange ell r)
    (mask : VertexSet ell) {aligned : Fin m → Bool} (ha : AllAligned ell aligned)
    {i : Fin m} {k : Fin (ell i)} (hk : CentreTarget i k) (hdst : Has mask (.arm i k)) :
    CompletionDominates (objectList ell r) Has (project mask aligned)
      (project (Projection.drop mask .centre) aligned) := by
  classical
  let p := project mask aligned
  let objects := objectList ell r
  let dst : Vertex ell := .arm i k
  let remove := fun P : VertexSet ell => Projection.drop P .centre
  let eligible := fun P : VertexSet ell => Has P .centre ∧ ¬ Has P dst
  let move := fun P : VertexSet ell => swapLabel P .centre dst
  have hne : (Vertex.centre : Vertex ell) ≠ dst := by
    intro h
    change (Vertex.centre : Vertex ell) = .arm i k at h
    cases h
  intro G hG
  have answer := erase_completion_stage (vertexSets ell) objects p Has .centre dst hne
    eligible move remove (fun _ => Iff.rfl) (fun P _ => has_swapLabel P .centre dst)
    (fun P Q hP hQ => swapLabel_inj hne hP hQ)
    (fun P v => Projection.has_drop P .centre v)
    (fun P hP _ => centre_swap_weight ha hk hdst hP) (by
      intro F opt stable s
      dsimp only
      let incident := fun P : VertexSet ell =>
        ∃ Q ∈ F, ¬ Related Has (remove P) (remove Q)
      let X := select F (fun P => incident P ∧ labelColour Has dst P = s)
      let S := select objects (fun A => p A ∈ X)
      let mate := fun P => if h : incident P then Classical.choose h else P
      let bad := fun A => remove (mate (p A))
      let next := fun A T => edgeByChoice (uncentre A) (bad A) [] T
      have mate_spec {P : VertexSet ell} (h : incident P) :
          mate P ∈ F ∧ ¬ Related Has (remove P) (remove (mate P)) := by
        unfold mate
        rw [dif_pos h]
        exact Classical.choose_spec h
      have in_colour {A : VertexSet ell} (hA : A ∈ S) :
          p A ∈ F ∧ incident (p A) := by
        have hx := (mem_select.mp hA).2
        exact ⟨(mem_select.mp hx).1,(mem_select.mp hx).2.1⟩
      have centre_pair {A : VertexSet ell} (hA : A ∈ S) :
          Has (p A) .centre ∧ Has (mate (p A)) .centre := by
        obtain ⟨hT,hi⟩ := in_colour hA
        obtain ⟨hM,hbad⟩ := mate_spec hi
        exact both_centre_of_conflict (opt.1.2.2 _ hT _ hM) hbad
      have on {A : VertexSet ell} (hA : A ∈ S) : Has A .centre :=
        ((centre_trace_iff _ _ _).mp (centre_pair hA).1).2
      have ranks {A : VertexSet ell} (hA : A ∈ S) : RankIndependent r A :=
        mem_objectList.mp (mem_select.mp hA).1
      have base_card {A : VertexSet ell} (hA : A ∈ S) : card (uncentre A) = r - 1 := by
        have h := (uncentre_card (on hA)).trans (ranks hA).2
        omega
      have row (A : VertexSet ell) (hA : A ∈ S) : r ≤ count objects (next A) := by
        have hc : card (bad A) ≤ r - 1 := forbidden_card (centre_pair hA).2
          (opt.1.2.1 _ (mate_spec (in_colour hA).2).1).2
        have hs := enough_after_drop hm hl hr (uncentre_noCentre A) (base_card hA)
        have hmany := good_insertions hr.1 hc hs
        have hcount := row_of_choices objects (uncentre A) (bad A) []
          (fun v hv => mem_objectList.mpr
            (choice_insert_rank hv hr.1 (uncentre_independent (ranks hA).1 (on hA)) (base_card hA)))
        change (choices (uncentre A) (bad A) []).length ≤ count objects (next A) at hcount
        omega
      have col (T : VertexSet ell) (hT : T ∈ objects) : count S (fun A => next A T) ≤ r := by
        let charge := select (vertices ell).items (Has T)
        have hc := column_of_choices S (nodup_select (objectList_nodup ell r) _)
          uncentre bad (fun _ => []) T charge
          (fun A hA B hB => uncentre_injective (on hA) (on hB))
          (fun A hA v hv he => mem_select.mpr ⟨(vertices ell).full _,inserted_in_target he⟩)
        change count S (fun A => next A T) ≤ charge.length at hc
        rw [show charge.length = r from (charge_full T).trans (mem_objectList.mp hT).2] at hc
        exact hc
      obtain ⟨targets,ht,hcard,hmem⟩ := incidence_targets S objects
        (objectList_nodup ell r) next r hr.1 row col
      refine ⟨targets,ht,fun T hT => (hmem T hT).1,hcard,?_⟩
      intro T hT
      obtain ⟨_,A,hA,v,hv,rfl⟩ := hmem T hT
      have hAX : p A ∈ X := (mem_select.mp hA).2
      obtain ⟨hM,hbad⟩ := mate_spec (in_colour hA).2
      have hvn := (choice_is_arm hv).1
      have hproj (w : Vertex ell) :
          Has (p (insert (uncentre A) v)) w ↔
            Has (remove (p A)) w ∨ (w = v ∧ Has mask v ∧ ¬ Suppressed aligned v) := by
        change Has (project mask aligned (insert (uncentre A) v)) w ↔ _
        rw [has_project_insert_off (uncentre_noCentre A) hvn,project_uncentre mask ha (on hA)]
      refine ⟨fun h => (choice_insert_noCentre hv (uncentre_noCentre A))
        ((centre_trace_iff _ _ _).mp h).2, p A,hAX,fun w hw => (hproj w).mpr (.inl hw),
        mate (p A),hM,hbad,?_⟩
      rintro ⟨w,hT,hW⟩
      rcases (hproj w).mp hT with h | ⟨rfl,_,_⟩
      · exact hbad ⟨w,h,(Projection.has_drop _ _ _).mpr ⟨((Projection.has_drop _ _ _).mp h).1,hW⟩⟩
      · exact (mem_choices.mp hv).2.1
          ((Projection.has_drop _ _ _).mpr ⟨hvn,hW⟩))
    hG
  obtain ⟨H,hH,hw⟩ := answer
  have hp : (fun A => remove (p A)) = project (Projection.drop mask .centre) aligned :=
    funext fun A => (drop_project mask aligned A .centre).symm
  rw [hp] at hH hw
  exact ⟨H,hH,hw⟩

#print axioms centre_swap_weight
#print axioms erase_centre

end General.CentreErasure

