module

/- SPDX-License-Identifier: MIT -/
public import General.ArmMoves
public import General.InitialCompression
public import General.Projection

@[expose] public section

namespace General.InitialGraph

open PairSeat WeightedErasure InitialCompression

variable {m : Nat} {ell : Fin m → Nat}

/-- The vertex immediately preceding a leaf on an arm of length 2 or at
least 4. In particular, the second position on a length-three arm stays
visible until the centre-dependent renaming. -/
def LeafPivot : Vertex ell → Prop
  | .centre => False
  | .arm i k => (ell i = 2 ∨ 4 ≤ ell i) ∧ k.val + 2 = ell i

def leafDest : Vertex ell → Vertex ell
  | .centre => .centre
  | .arm i k => leaf i (Nat.zero_lt_of_lt k.isLt)

theorem leafDest_notPivot (v : Vertex ell) : ¬ LeafPivot (leafDest v) := by
  cases v with
  | centre => exact id
  | arm i k =>
    intro h
    change (ell i = 2 ∨ 4 ≤ ell i) ∧ (ell i - 1) + 2 = ell i at h
    have := k.isLt
    omega

theorem leafPivot_edge {v : Vertex ell} (hv : LeafPivot v) :
    Edge v (leafDest v) := by
  cases v with
  | centre => exact hv.elim
  | arm i k =>
    change (ell i = 2 ∨ 4 ≤ ell i) ∧ k.val + 2 = ell i at hv
    exact ⟨rfl, .inl (by change k.val + 1 = ell i - 1; omega)⟩

theorem leafDest_only_neighbor {v w : Vertex ell} (hv : LeafPivot v)
    (he : Edge (leafDest v) w) : w = v := by
  cases v with
  | centre => exact hv.elim
  | arm i k =>
    change (ell i = 2 ∨ 4 ≤ ell i) ∧ k.val + 2 = ell i at hv
    cases w with
    | centre =>
      change ell i - 1 = 0 at he
      omega
    | arm j t =>
      change i = j ∧ ((ell i - 1) + 1 = t.val ∨ t.val + 1 = ell i - 1) at he
      obtain ⟨rfl, he⟩ := he
      have ht := t.isLt
      exact congrArg (Vertex.arm i) (Fin.ext (by omega))

theorem replace_valid {r : Nat} {A : VertexSet ell} {src dst : Vertex ell}
    (hA : RankIndependent r A) (hs : Has A src) (hd : ¬ Has A dst)
    (honly : ∀ w, Has A w → Edge dst w → w = src) :
    RankIndependent r (Projection.swapLabel A src dst) := by
  have he : Projection.swapLabel A src dst = ArmMoves.insert (ArmMoves.drop A src) dst := by
    apply vertexSet_ext
    intro w
    rw [Projection.has_swapLabel, ArmMoves.has_insert, ArmMoves.has_drop]
    exact ⟨fun h => h.elim Or.inr (fun q => .inl ⟨q.2,q.1⟩),
      fun h => h.elim (fun q => .inr ⟨q.2,q.1⟩) Or.inl⟩
  rw [he]
  refine ⟨ArmMoves.independent_insert (ArmMoves.independent_drop hA.1) ?_, ?_⟩
  · intro w hw h
    exact ((ArmMoves.has_drop _ _ _).mp hw).2 (honly w ((ArmMoves.has_drop _ _ _).mp hw).1 h)
  · rw [ArmMoves.card_insert (fun h => hd ((ArmMoves.has_drop _ _ _).mp h).1),
      ArmMoves.card_drop hs]
    exact hA.2

noncomputable def leafPivots (ell : Fin m → Nat) : List (Vertex ell) :=
  select (vertices ell).items LeafPivot

theorem mem_leafPivots (v : Vertex ell) : v ∈ leafPivots ell ↔ LeafPivot v :=
  ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨(vertices ell).full v,h⟩⟩

noncomputable def initialMask (ell : Fin m → Nat) : VertexSet ell :=
  ofPredicate (fun v => ¬ LeafPivot v)

theorem has_initialMask (v : Vertex ell) : Has (initialMask ell) v ↔ ¬ LeafPivot v :=
  ofPredicate_has _ _

noncomputable def leafBad (A : VertexSet ell) : VertexSet ell :=
  ofPredicate (fun v => LeafPivot v ∧ Has A v)

theorem leafBad_step {A : VertexSet ell} {src : Vertex ell} (hp : LeafPivot src)
    (hs : Has A src) :
    card (leafBad (Projection.swapLabel A src (leafDest src))) < card (leafBad A) := by
  have e : leafBad (Projection.swapLabel A src (leafDest src)) =
      ArmMoves.drop (leafBad A) src := by
    apply vertexSet_ext
    intro v
    rw [leafBad, ofPredicate_has, Projection.has_swapLabel, ArmMoves.has_drop,
      leafBad, ofPredicate_has]
    constructor
    · rintro ⟨h, hd | ⟨hs',hv⟩⟩
      · exact (leafDest_notPivot src (hd ▸ h)).elim
      · exact ⟨⟨h,hv⟩,hs'⟩
    · rintro ⟨⟨h,hv⟩,hs'⟩
      exact ⟨h,.inr ⟨hs',hv⟩⟩
  have h : Has (leafBad A) src := (ofPredicate_has _ _).mpr ⟨hp,hs⟩
  rw [e]
  have hcard := ArmMoves.card_drop h
  omega

/-- Apply all real leaf-predecessor pushes, then hide precisely those
predecessor labels. Nothing has yet been aligned at the centre. -/
theorem leaf_compress_project {r : Nat} {F : List (VertexSet ell)}
    (hn : F.Nodup) (hF : ∀ A ∈ F, RankIndependent r A) (hm : MeetsOn F Has) :
    ∃ G : List (VertexSet ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧
      MeetsOn G (fun A => Has (Projection.project (initialMask ell) (fun _ => false) A)) := by
  let ps := leafPivots ell
  let eligible := fun v (A : VertexSet ell) => Has A v ∧ ¬ Has A (leafDest v)
  let move := fun v (A : VertexSet ell) => Projection.swapLabel A v (leafDest v)
  obtain ⟨G,hd,hl,hG,hi,hstab⟩ :=
    stabilize_all ps Has (RankIndependent r) (fun A => card (leafBad A))
      id leafDest eligible move
      (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ _ => Projection.has_swapLabel _ _ _)
      (fun v hv _ _ ha hb =>
        Projection.swapLabel_inj (fun h => by
          have he := leafPivot_edge ((mem_leafPivots v).mp hv)
          rw [← h] at he
          exact edge_irrefl _ he) ha hb)
      (fun v hv _ hA h => replace_valid hA h.1 h.2
        (fun _ _ => leafDest_only_neighbor ((mem_leafPivots v).mp hv)))
      (fun v hv _ _ h => leafBad_step ((mem_leafPivots v).mp hv) h.1) hn hF hm
  have hGone := stable_delete_pivots ps leafDest eligible move hi hstab
    (fun v _ hv => leafDest_notPivot v ((mem_leafPivots _).mp hv))
    (fun v hv A hA ha =>
      ⟨ha,fun hb => (hG A hA).1 ha hb (leafPivot_edge ((mem_leafPivots v).mp hv))⟩)
    (fun v hv A hA ha hb =>
      (hG A hA).1 ha hb (leafPivot_edge ((mem_leafPivots v).mp hv)))
    (fun _ _ _ _ _ => Projection.has_swapLabel _ _ _)
  refine ⟨G,hd,hl,hG,?_⟩
  intro A hA B hB
  obtain ⟨v,⟨hv,ha⟩,⟨_,hb⟩⟩ := hGone A hA B hB
  have hM : Has (initialMask ell) v := (has_initialMask v).mpr
    (fun hp => hv ((mem_leafPivots v).mpr hp))
  exact ⟨v,(Projection.has_project _ _ _ _).mpr ⟨hM,(Projection.visible_unaligned _ _).mpr ha⟩,
    (Projection.has_project _ _ _ _).mpr ⟨hM,(Projection.visible_unaligned _ _).mpr hb⟩⟩

#print axioms leaf_compress_project


def firstSite (i : Fin m) (h : 3 ≤ ell i) : Vertex ell :=
  .arm i ⟨0, by omega⟩

def secondSite (i : Fin m) (h : 3 ≤ ell i) : Vertex ell :=
  .arm i ⟨1, by omega⟩

def alignAt (a : Fin m → Bool) (i : Fin m) : Fin m → Bool :=
  fun j => if j = i then true else a j

private theorem first_visibleMask (i : Fin m) (h : 3 ≤ ell i) :
    Has (initialMask ell) (firstSite i h) := by
  apply (has_initialMask _).mpr
  change ¬ ((ell i = 2 ∨ 4 ≤ ell i) ∧ 0 + 2 = ell i)
  omega

private theorem second_visibleMask (i : Fin m) (h : 3 ≤ ell i) :
    Has (initialMask ell) (secondSite i h) := by
  apply (has_initialMask _).mpr
  change ¬ ((ell i = 2 ∨ 4 ≤ ell i) ∧ 1 + 2 = ell i)
  omega

private theorem first_ne_second (i : Fin m) (h : 3 ≤ ell i) :
    firstSite i h ≠ secondSite i h := by
  intro e
  have he := congrArg (fun v : Vertex ell => match v with
    | .centre => 0
    | .arm _ k => k.val) e
  change (0 : Nat) = 1 at he
  omega

private theorem first_second_edge (i : Fin m) (h : 3 ≤ ell i) :
    Edge (firstSite i h) (secondSite i h) :=
  ⟨rfl,.inl rfl⟩

private theorem decode_centre_eq {a : Fin m → Bool} {A B : VertexSet ell}
    (h : A .centre = B .centre) (v : Vertex ell) :
    Projection.decode a A v = Projection.decode a B v := by
  cases v with
  | centre => rfl
  | arm i k => simp only [Projection.decode, h]

private theorem decode_align_away (a : Fin m → Bool) (i : Fin m) (h : 3 ≤ ell i)
    (A : VertexSet ell) {v : Vertex ell}
    (hv0 : v ≠ firstSite i h) (hv1 : v ≠ secondSite i h) :
    Projection.decode (alignAt a i) A v = Projection.decode a A v := by
  cases v with
  | centre => rfl
  | arm j k =>
    by_cases hj : j = i
    · subst j
      have hk0 : k.val ≠ 0 := fun h0 => hv0 (congrArg (Vertex.arm i) (Fin.ext h0))
      have hk1 : k.val ≠ 1 := fun h1 => hv1 (congrArg (Vertex.arm i) (Fin.ext h1))
      by_cases ha : a i = true <;> simp [Projection.decode, alignAt, h, ha, hk0, hk1]
    · simp [Projection.decode, alignAt, hj]

/-- One step of the initial state-dependent alignment. It changes no
object containing the centre; an object missing the centre can instead
move its physical second point to the first point on the current arm. -/
theorem align_arm {r : Nat} {F : List (VertexSet ell)} {a : Fin m → Bool}
    (i : Fin m) (h : 3 ≤ ell i) (ha : a i = false)
    (hn : F.Nodup) (hF : ∀ A ∈ F, RankIndependent r A)
    (hIntersect : MeetsOn F (fun A => Has (Projection.project (initialMask ell) a A))) :
    ∃ G : List (VertexSet ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧
      MeetsOn G (fun A => Has (Projection.project (initialMask ell) (alignAt a i) A)) := by
  classical
  let src := secondSite i h
  let dst := firstSite i h
  let on := fun (A : VertexSet ell) => Has A .centre
  let eligible := fun (A : VertexSet ell) => ¬ on A ∧ Has A src ∧ ¬ Has A dst
  let move := fun (A : VertexSet ell) => Projection.swapLabel A src dst
  let old := fun (A : VertexSet ell) => Has (Projection.project (initialMask ell) a A)
  let new := fun (A : VertexSet ell) => Has (Projection.project (initialMask ell) (alignAt a i) A)
  have noCentreSrc : (Vertex.centre : Vertex ell) ≠ src := by simp [src, secondSite]
  have noCentreDst : (Vertex.centre : Vertex ell) ≠ dst := by simp [dst, firstSite]
  have nds : dst ≠ src := first_ne_second i h
  have oldS (A : VertexSet ell) : old A src ↔ Has A src := by
    change Has (Projection.project (initialMask ell) a A) src ↔ Has A src
    rw [Projection.has_project]
    have hd : Projection.decode a A src = some src := by simp [src, secondSite, Projection.decode, ha]
    rw [Projection.visible_iff_decode hd]
    exact and_iff_right (second_visibleMask i h)
  have oldD (A : VertexSet ell) : old A dst ↔ Has A dst := by
    change Has (Projection.project (initialMask ell) a A) dst ↔ Has A dst
    rw [Projection.has_project]
    have hd : Projection.decode a A dst = some dst := by simp [dst, firstSite, Projection.decode, ha]
    rw [Projection.visible_iff_decode hd]
    exact and_iff_right (first_visibleMask i h)
  have newD (A : VertexSet ell) (q : Bool) (hq : A .centre = q) :
      new A dst ↔ Has A (if q then src else dst) := by
    change Has (Projection.project (initialMask ell) (alignAt a i) A) dst ↔ _
    rw [Projection.has_project]
    have hd : Projection.decode (alignAt a i) A dst = some (if q then src else dst) := by
      cases q <;> simp [dst, src, firstSite, secondSite, Projection.decode, alignAt, h, hq]
    rw [Projection.visible_iff_decode hd]
    exact and_iff_right (first_visibleMask i h)
  have sourceExcludes (A : VertexSet ell) (hA : A ∈ F) (hp : Has A src) : ¬ Has A dst :=
    fun hd => (hF A hA).1 hd hp (first_second_edge i h)
  have destExcludesCentre (A : VertexSet ell) (hA : A ∈ F) (hp : Has A dst) : ¬ on A :=
    fun hc => (hF A hA).1 hc hp (show Edge .centre dst from rfl)
  have centreMove (A : VertexSet ell) : move A .centre = A .centre := by
    have e : Has (move A) .centre ↔ Has A .centre := by
      rw [show move A = Projection.swapLabel A src dst from rfl, Projection.has_swapLabel]
      simp [noCentreDst, noCentreSrc]
    change (move A .centre = true ↔ A .centre = true) at e
    cases hm : move A .centre <;> cases hf : A .centre <;> simp_all
  have rankMove (A : VertexSet ell) (hA : A ∈ F) (he : eligible A) :
      RankIndependent r (move A) := by
    apply replace_valid (hF A hA) he.2.1 he.2.2
    intro w hw hedge
    cases w with
    | centre => exact (he.1 hw).elim
    | arm j k =>
      change i = j ∧ (0 + 1 = k.val ∨ k.val + 1 = 0) at hedge
      obtain ⟨rfl, hh⟩ := hedge
      exact congrArg (Vertex.arm i) (Fin.ext (by change k.val = 1; omega))
  have decodeOff (A : VertexSet ell) {v u : Vertex ell}
      (hv : Projection.decode a A v = some u) (hvS : v ≠ src) (hvD : v ≠ dst) :
      u ≠ src ∧ u ≠ dst := by
    refine ⟨?_,?_⟩
    · intro e; subst u
      have hv' := Projection.decode_encode hv
      have hs : Projection.encode a A src = src :=
        by simp [src, secondSite, Projection.encode, ha]
      exact hvS (hv'.symm.trans hs)
    · intro e; subst u
      have hv' := Projection.decode_encode hv
      have hd : Projection.encode a A dst = dst :=
        by simp [dst, firstSite, Projection.encode, ha]
      exact hvD (hv'.symm.trans hd)
  have oldMove (A : VertexSet ell) (hA : A ∈ F) (he : eligible A) (v : Vertex ell) :
      old (move A) v ↔ v = dst ∨ (v ≠ src ∧ old A v) := by
    by_cases vd : v = dst
    · subst v
      rw [oldD]
      simp [move, Projection.has_swapLabel]
    by_cases vs : v = src
    · subst v
      rw [oldS]
      simp [move, Projection.has_swapLabel, Ne.symm nds]
    change Has (Projection.project (initialMask ell) a (move A)) v ↔
      v = dst ∨ (v ≠ src ∧ Has (Projection.project (initialMask ell) a A) v)
    simp only [vd, false_or, Projection.has_project]
    constructor
    · rintro ⟨hv, u, hd, hu⟩
      rw [decode_centre_eq (centreMove A)] at hd
      rcases (Projection.has_swapLabel _ _ _ _).mp hu with ed | ⟨_,hu⟩
      · exact ((decodeOff A hd vs vd).2 ed).elim
      · exact ⟨vs,hv,u,hd,hu⟩
    · rintro ⟨_,hv,u,hd,hu⟩
      refine ⟨hv,u,?_,(Projection.has_swapLabel _ _ _ _).mpr (.inr ⟨(decodeOff A hd vs vd).1,hu⟩)⟩
      rwa [decode_centre_eq (centreMove A)]
  have keep (A : VertexSet ell) (hA : A ∈ F) (v : Vertex ell) (vs : v ≠ src)
      (hp : old A v) : new (imageAt F eligible move A) v := by
    by_cases vd : v = dst
    · subst v
      have hd := (oldD A).mp hp
      have hs : ¬ Has A src := fun hs => sourceExcludes A hA hs hd
      have hno : ¬ (eligible A ∧ move A ∉ F) := fun he => hs he.1.2.1
      have hc : A .centre = false := by cases hca : A .centre <;> simp_all [on,Has,destExcludesCentre A hA hd]
      rw [imageAt, if_neg hno]
      exact (newD A false hc).mpr hd
    change Has (Projection.project (initialMask ell) a A) v at hp
    obtain ⟨hv,u,hd,hu⟩ := (Projection.has_project _ _ _ _).mp hp
    change Has (Projection.project (initialMask ell) (alignAt a i) (imageAt F eligible move A)) v
    refine (Projection.has_project _ _ _ _).mpr ⟨hv,u,?_,?_⟩
    · rw [decode_align_away a i h _ vd vs, imageAt]
      by_cases e : eligible A ∧ move A ∉ F
      · simpa only [if_pos e, decode_centre_eq (centreMove A)] using hd
      · simpa only [if_neg e] using hd
    · rw [imageAt]
      by_cases e : eligible A ∧ move A ∉ F
      · rw [if_pos e]
        exact (Projection.has_swapLabel _ _ _ _).mpr (.inr ⟨(decodeOff A hd vs vd).1,hu⟩)
      · rwa [if_neg e]
  have alias (A : VertexSet ell) (hA : A ∈ F) (hp : old A src)
      (hm : on A ∨ (eligible A ∧ move A ∉ F)) : new (imageAt F eligible move A) dst := by
    rcases hm with hc | hm
    · have hnot : ¬ (eligible A ∧ move A ∉ F) := fun he => he.1.1 hc
      rw [imageAt, if_neg hnot]
      exact (newD A true hc).mpr ((oldS A).mp hp)
    · have hc : A .centre = false := by
        cases hca : A .centre
        · rfl
        · exact (hm.1.1 hca).elim
      rw [imageAt, if_pos hm]
      exact (newD (move A) false ((centreMove A).trans hc)).mpr
        ((Projection.has_swapLabel _ _ _ _).mpr (.inl rfl))
  refine ⟨shift F eligible move, shift_nodup hn ?_, List.length_map _, shift_valid hF rankMove, ?_⟩
  · intro A B heA heB eq
    exact Projection.swapLabel_inj (Ne.symm nds) heA.2 heB.2 eq
  · exact align_meets on eligible move src dst hIntersect
      (fun A hA => ⟨fun h => ⟨h.1,(oldS A).mpr h.2.1⟩,fun h =>
        let hs := (oldS A).mp h.2; ⟨h.1,hs,sourceExcludes A hA hs⟩⟩)
      (fun A hf hs hd => sourceExcludes A hf ((oldS A).mp hs) ((oldD A).mp hd))
      oldMove keep alias

#print axioms align_arm


private theorem decode_align_short (a : Fin m → Bool) (i : Fin m)
    (h : ¬ 3 ≤ ell i) (A : VertexSet ell) (v : Vertex ell) :
    Projection.decode (alignAt a i) A v = Projection.decode a A v := by
  cases v with
  | centre => rfl
  | arm j k =>
    by_cases hj : j = i
    · subst j
      simp [Projection.decode, alignAt, h]
    · simp [Projection.decode, alignAt, hj]

/-- Process the remaining arm indices one at a time. The invariant records
exactly which arm flags are still false. Length-one and length-two flags
are harmless because their decoders ignore alignment. -/
theorem align_remaining {r : Nat} (remaining : List (Fin m)) (hN : remaining.Nodup)
    {a : Fin m → Bool} (hr : ∀ i, a i = false ↔ i ∈ remaining)
    {F : List (VertexSet ell)} (hn : F.Nodup) (hF : ∀ A ∈ F, RankIndependent r A)
    (hm : MeetsOn F (fun A => Has (Projection.project (initialMask ell) a A))) :
    ∃ G : List (VertexSet ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧
      MeetsOn G (fun A => Has (Projection.project (initialMask ell) (fun _ => true) A)) := by
  induction remaining generalizing a F with
  | nil =>
    have ha : a = fun _ => true := by
      funext i
      cases he : a i
      · exact False.elim (List.not_mem_nil ((hr i).mp he))
      · rfl
    subst a
    exact ⟨F,hn,rfl,hF,hm⟩
  | cons i rest ih =>
    have hh := List.nodup_cons.mp hN
    have low : a i = false := (hr i).mpr (List.mem_cons.mpr (.inl rfl))
    have inv (j : Fin m) : alignAt a i j = false ↔ j ∈ rest := by
      by_cases hj : j = i
      · subst j
        simp [alignAt, hh.1]
      · simp [alignAt, hj, hr j, List.mem_cons]
    have step :
        ∃ K : List (VertexSet ell), K.Nodup ∧ K.length = F.length ∧
          (∀ A ∈ K, RankIndependent r A) ∧
          MeetsOn K (fun A => Has (Projection.project (initialMask ell) (alignAt a i) A)) := by
      by_cases hl : 3 ≤ ell i
      · exact align_arm i hl low hn hF hm
      · refine ⟨F,hn,rfl,hF,?_⟩
        intro A hA B hB
        obtain ⟨v,hvA,hvB⟩ := hm A hA B hB
        have aux (X : VertexSet ell) :
            Has (Projection.project (initialMask ell) (alignAt a i) X) v ↔
              Has (Projection.project (initialMask ell) a X) v := by
          simp only [Projection.has_project, Projection.visible, decode_align_short a i hl]
        exact ⟨v,(aux A).mpr hvA,(aux B).mpr hvB⟩
    obtain ⟨K,hKn,hKl,hKr,hKm⟩ := step
    obtain ⟨G,hGn,hGl,hGr,hGm⟩ := ih hh.2 inv hKn hKr hKm
    exact ⟨G,hGn,hGl.trans hKl,hGr,hGm⟩

theorem initial_project {r : Nat} {F : List (VertexSet ell)}
    (hn : F.Nodup) (hF : ∀ A ∈ F, RankIndependent r A) (hm : MeetsOn F Has) :
    ∃ G : List (VertexSet ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧
      MeetsOn G (fun A => Has (Projection.project (initialMask ell) (fun _ => true) A)) := by
  obtain ⟨K,hKn,hKl,hKr,hKm⟩ := leaf_compress_project hn hF hm
  obtain ⟨G,hGn,hGl,hGr,hGm⟩ :=
    align_remaining (indices m) (nodup_indices m) (a := fun _ => false) (fun i => iff_of_true rfl (mem_indices i))
      hKn hKr hKm
  exact ⟨G,hGn,hGl.trans hKl,hGr,hGm⟩

/-- The mask that explicitly excludes the second site on all long arms is
equivalent after alignment. This is the initial mask before processing
the centre and interior labels. -/
theorem initial_mask_project_eq (mask A : VertexSet ell)
    (hC : Has mask .centre)
    (hV : ∀ (i : Fin m) (k : Fin (ell i)), Has mask (.arm i k) ↔
      (k.val = 0 ∧ 3 ≤ ell i) ∨ (k.val = ell i - 1) ∨ (2 ≤ k.val ∧ k.val + 3 ≤ ell i)) :
    Projection.project mask (fun _ => true) A =
      Projection.project (initialMask ell) (fun _ => true) A := by
  apply vertexSet_ext
  intro v
  simp only [Projection.has_project, has_initialMask]
  cases v with
  | centre => change (Has mask .centre ∧ _) ↔ (¬ False ∧ _); simp [hC]
  | arm i k =>
    by_cases h : 3 ≤ ell i ∧ k.val = 1
    · have h0 : k.val ≠ 0 := by omega
      have hh : true = true ∧ 3 ≤ ell i := ⟨rfl,h.1⟩
      simp [Projection.visible, Projection.decode, hh, h0, h.2]
    · have hmask : Has mask (.arm i k) ↔ ¬ LeafPivot (.arm i k) := by
        rw [hV]
        change ((k.val = 0 ∧ 3 ≤ ell i) ∨ k.val = ell i - 1 ∨ (2 ≤ k.val ∧ k.val + 3 ≤ ell i)) ↔
          ¬ ((ell i = 2 ∨ 4 ≤ ell i) ∧ k.val + 2 = ell i)
        have hk := k.isLt
        omega
      rw [hmask]

theorem initial_project_exact {r : Nat} {F : List (VertexSet ell)} (mask : VertexSet ell)
    (hC : Has mask .centre)
    (hV : ∀ (i : Fin m) (k : Fin (ell i)), Has mask (.arm i k) ↔
      (k.val = 0 ∧ 3 ≤ ell i) ∨ (k.val = ell i - 1) ∨ (2 ≤ k.val ∧ k.val + 3 ≤ ell i))
    (hn : F.Nodup) (hF : ∀ A ∈ F, RankIndependent r A) (hm : MeetsOn F Has) :
    ∃ G : List (VertexSet ell), G.Nodup ∧ G.length = F.length ∧
      (∀ A ∈ G, RankIndependent r A) ∧
      MeetsOn G (fun A => Has (Projection.project mask (fun _ => true) A)) := by
  obtain ⟨G,hGn,hGl,hGr,hGm⟩ := initial_project hn hF hm
  refine ⟨G,hGn,hGl,hGr,?_⟩
  intro A hA B hB
  simpa only [initial_mask_project_eq mask _ hC hV] using hGm A hA B hB

#print axioms initial_project
#print axioms initial_project_exact

end General.InitialGraph

