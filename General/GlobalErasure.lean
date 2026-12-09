module

/- SPDX-License-Identifier: MIT -/
public import General.MaskSchedule
public import General.CentreErasure
public import General.InternalErasure

@[expose] public section

namespace General.GlobalErasure

open PairSeat
open Projection WeightedErasure MaskSchedule EndpointLabels

variable {m : Nat} {ell : Fin m → Nat}

def KeepFirst (mask : VertexSet ell) : Prop :=
  ∀ (i : Fin m) (k : Fin (ell i)), k.val = 0 → 3 ≤ ell i → Has mask (.arm i k)

theorem initialMask_keepFirst (ell : Fin m → Nat) : KeepFirst (initialMask ell) :=
  fun _ _ h hl => initialMask_has_first ⟨h,hl⟩

theorem keepFirst_drop {mask : VertexSet ell} {y : Vertex ell} (hf : KeepFirst mask)
    (hy : ∀ (i : Fin m) (k : Fin (ell i)), k.val = 0 → 3 ≤ ell i → Vertex.arm i k ≠ y) :
    KeepFirst (drop mask y) :=
  fun i k h hl => (has_drop _ _ _).mpr ⟨hy i k h hl, hf i k h hl⟩

theorem interior_ne_leaf {i j : Fin m} {k : Fin (ell i)} (h : Interior i k)
    (hj : 0 < ell j) : leaf j hj ≠ .arm i k := by
  intro he
  have hh := congrArg (fun v : Vertex ell => match v with | .centre => none | .arm a p => some (a,p.val)) he
  change some (j,ell j-1) = some (i,k.val) at hh
  have hp := Option.some.inj hh
  have heq : j = i := congrArg Prod.fst hp
  subst j
  have := congrArg Prod.snd hp
  unfold Interior at h
  omega

theorem interior_ne_first {i j : Fin m} {k : Fin (ell i)} {a : Fin (ell j)}
    (h : Interior i k) (ha : a.val = 0) : Vertex.arm j a ≠ Vertex.arm i k := by
  intro he
  have he' := congrArg (fun v : Vertex ell => match v with | .centre => 0 | .arm _ p => p.val) he
  change a.val = k.val at he'
  unfold Interior at h
  omega

/-- Iterate the actual per-arm erasures using the leftmost admissible
    internal site, leaving all first labels and leaves in the common mask. -/
theorem finish_interior {r : Nat} {mask : VertexSet ell} (hl : ∀ i, 0 < ell i)
    (hm : InProgressMask mask) (hL : KeepLeaves hl mask) (hF : KeepFirst mask)
    (step : ∀ M, InProgressMask M → KeepLeaves hl M → KeepFirst M →
      ∀ (i : Fin m) (k : Fin (ell i)), Has M (.arm i k) → Interior i k →
      (∀ j : Fin (ell i), 0 < j.val → j.val < k.val → ¬ Has M (.arm i j)) →
      CompletionDominates (objectList ell r) Has
        (project M (fun _ => true)) (project (drop M (.arm i k)) (fun _ => true))) :
    ∃ T, AtEndpoints T ∧ KeepLeaves hl T ∧ KeepFirst T ∧
      CompletionDominates (objectList ell r) Has
        (project mask (fun _ => true)) (project T (fun _ => true)) := by
  let good := fun M : VertexSet ell => InProgressMask M ∧ KeepLeaves hl M ∧ KeepFirst M
  have hs (M) (hM : good M) (hD : ¬ AtEndpoints M) :
      ∃ y, Has M y ∧ good (drop M y) ∧
        CompletionDominates (objectList ell r) Has
          (project M (fun _ => true)) (project (drop M y) (fun _ => true)) := by
    obtain ⟨i,k,hk,hI,hBefore⟩ := choose_internal hM.1 hD
    exact ⟨.arm i k,hk,⟨inProgress_drop hM.1 _,keepLeaves_drop hM.2.1 (fun j => interior_ne_leaf hI (hl j)),
      keepFirst_drop hM.2.2 (fun j a ha _ => interior_ne_first hI ha)⟩,
      step M hM.1 hM.2.1 hM.2.2 i k hk hI hBefore⟩
  obtain ⟨T,ht,hd,h⟩ := finish_mask r good AtEndpoints hs mask ⟨hm,hL,hF⟩
  exact ⟨T,hd,ht.2.1,ht.2.2,h⟩

theorem erase_initial_centre {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i) (hr : InRange ell r) :
    CompletionDominates (objectList ell r) Has (project (initialMask ell) (fun _ => true))
      (project (drop (initialMask ell) .centre) (fun _ => true)) := by
  let i : Fin m := ⟨0,hm⟩
  have h := hl i
  by_cases hlong : 3 ≤ ell i
  · let k : Fin (ell i) := ⟨0,h⟩
    exact CentreErasure.erase_centre hm hl hr (initialMask ell)
      (fun _ _ => rfl) (i := i) (k := k) (.inl ⟨hlong,rfl⟩)
      (initialMask_has_first ⟨rfl,hlong⟩)
  · let k : Fin (ell i) := ⟨ell i-1, by omega⟩
    exact CentreErasure.erase_centre hm hl hr (initialMask ell)
      (fun _ _ => rfl) (i := i) (k := k) (.inr ⟨by omega,by dsimp [k]; omega⟩)
      (initialMask_has_leaf hl i)

theorem actual_endpoint_masks {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i) (hr : InRange ell r)
    (step : ∀ M, InProgressMask M → KeepLeaves hl M → KeepFirst M →
      ∀ (i : Fin m) (k : Fin (ell i)), Has M (.arm i k) → Interior i k →
      (∀ j : Fin (ell i), 0 < j.val → j.val < k.val → ¬ Has M (.arm i j)) →
      CompletionDominates (objectList ell r) Has
        (project M (fun _ => true)) (project (drop M (.arm i k)) (fun _ => true))) :
    ∃ T, AtEndpoints T ∧ KeepLeaves hl T ∧
      CompletionDominates (objectList ell r) Has
        (project (initialMask ell) (fun _ => true)) (project T (fun _ => true)) := by
  have hL : KeepLeaves hl (drop (initialMask ell) .centre) :=
    keepLeaves_drop (initialMask_has_leaf hl) (fun i he => by
      change Vertex.arm i _ = .centre at he
      cases he)
  have hF : KeepFirst (drop (initialMask ell) .centre) :=
    keepFirst_drop (initialMask_keepFirst ell) (fun _ _ _ _ he => by cases he)
  obtain ⟨T,hT,hTL,_,hStep⟩ := finish_interior hl (after_centre_inProgress ell) hL hF step
  exact ⟨T,hT,hTL,dominates_trans (erase_initial_centre hm hl hr) hStep⟩

/-- The completed internal step sequence derived from the actual graph
    operation, at every legal rank r≥2. -/
theorem actual_endpoint_masks_full {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (hr : InRange ell r) (hr₂ : 2 ≤ r) :
    ∃ T, AtEndpoints T ∧ KeepLeaves hl T ∧
      CompletionDominates (objectList ell r) Has
        (project (initialMask ell) (fun _ => true)) (project T (fun _ => true)) := by
  apply actual_endpoint_masks hm hl hr
  intro M hM _ hMF i k _ hIk hB
  have hI := hIk.1
  have hEnd := hIk.2
  let b : Fin (ell i) := ⟨k.val-1, by have := k.isLt; omega⟩
  have hb : 0 < b.val := by dsimp [b]; omega
  have hy : b.val + 1 < ell i := by dsimp [b]; omega
  have hpre : StageMoves.PrefixErased M i b := fun j hpos hle =>
    hB j hpos (by dsimp [b] at hle; omega)
  have hz : Has M (.arm i ⟨0, by have := hl i; omega⟩) := hMF i _ rfl (by omega)
  have h := InternalErasure.internal_stage hm hl hr hr₂ M (fun _ _ => rfl) hM.1 i b hb hy hpre hz
  have he : ArmMoves.pivot b hy = k := Fin.ext (by
    change b.val + 1 = k.val
    dsimp [b]
    omega)
  rwa [he] at h

end General.GlobalErasure
