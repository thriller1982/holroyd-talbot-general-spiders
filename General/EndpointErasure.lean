module

/- SPDX-License-Identifier: MIT -/
public import General.EndpointLabels
public import General.EndpointDrop
public import General.EndpointBudget
public import General.ForestRecurrence
public import General.CandidateReplacement

@[expose] public section

namespace General.EndpointErasure

open PairSeat Projection EndpointLabels EndpointDrop EndpointBudget ForestRecurrence WeightedErasure
open GraphCounts (Compatible compatible_off width width_on chosenCount first fixedFibreCount_exact
  independentPathForestCount_eq_forestCard)

variable {m : Nat} {ell : Fin m → Nat}

def widths (hl : ∀ i, 0 < ell i) (mask P : VertexSet ell) : Fin m → Nat :=
  fun i => width (ell i) false (leftChoice mask P i) (rightChoice hl mask P i)

noncomputable def canUseCentre (hl : ∀ i, 0 < ell i) (mask P : VertexSet ell) : Bool := by
  classical
  exact decide (∀ i, Compatible (ell i) true (leftChoice mask P i) (rightChoice hl mask P i))

theorem completionWeight_exact {mask P : VertexSet ell} (hl : ∀ i, 0 < ell i)
    (hm : AtEndpoints mask) (hp : Subset P mask) (r : Nat) (hc : card P ≤ r) :
    completionWeight (objectList ell r) (project mask (fun _ => true)) P =
      centerCard (widths hl mask P) (canUseCentre hl mask P) (r-card P) := by
  classical
  have hoff : ∀ i, Compatible (ell i) false (leftChoice mask P i) (rightChoice hl mask P i) :=
    fun i => compatible_off (leftChoice_long (i := i))
  have hlc : ∀ i, leftChoice mask P i ≠ none → 3 ≤ ell i := fun i => leftChoice_long
  have hw : (fun i => width (ell i) true (leftChoice mask P i) (rightChoice hl mask P i)) =
      (fun i => widths hl mask P i - 1) := funext fun i => width_on _ _ _
  rw [completionWeight_eq hl hm hp, fixedFibreCount_exact hl hlc, fixedFibreCount_exact hl hlc,
    chosenCount_eq_card hl hm hp]
  rw [if_pos (show (∀ i, Compatible (ell i) false (leftChoice mask P i)
      (rightChoice hl mask P i)) ∧ first false + card P ≤ r from ⟨hoff,by simpa only [first,Nat.zero_add] using hc⟩)]
  simp only [show first false = 0 from rfl, Nat.zero_add, independentPathForestCount_eq_forestCard]
  unfold centerCard canUseCentre
  by_cases h : ∀ i, Compatible (ell i) true (leftChoice mask P i) (rightChoice hl mask P i)
  · have hb : (by classical exact decide (∀ i, Compatible (ell i) true
        (leftChoice mask P i) (rightChoice hl mask P i)) : Bool) = true := by simp [h]
    rw [hb]
    simp only [if_true]
    cases he : r-card P with
    | zero =>
      have hn : ¬ ((∀ i, Compatible (ell i) true (leftChoice mask P i) (rightChoice hl mask P i)) ∧
          first true + card P ≤ r) := by
        intro hh
        have hR := hh.2
        change 1 + card P ≤ r at hR
        omega
      rw [if_neg hn]
      rfl
    | succ k =>
      have hR : first true + card P ≤ r := by
        change 1 + card P ≤ r
        omega
      rw [if_pos ⟨h,hR⟩, hw]
      have hs : r-(first true+card P) = k := by
        change r-(1+card P) = k
        omega
      rw [hs]
      rfl
  · have hb : (by classical exact decide (∀ i, Compatible (ell i) true
        (leftChoice mask P i) (rightChoice hl mask P i)) : Bool) = false := by simp [h]
    rw [hb]
    have hn : ¬ ((∀ i, Compatible (ell i) true (leftChoice mask P i) (rightChoice hl mask P i)) ∧
          first true + card P ≤ r) := fun hh => h hh.1
    rw [if_neg hn]
    rfl

theorem hits_submask {mask A : VertexSet ell} {aligned : Fin m → Bool} :
    Subset (project mask aligned A) mask :=
  fun v h => ((has_project _ _ _ _).mp h).1

theorem has_card_pos {A : VertexSet ell} {v : Vertex ell} (hv : Has A v) : 0 < card A := by
  rw [card_eq_count, count_length]
  exact List.length_pos_of_mem (mem_select.mpr ⟨(vertices ell).full v,hv⟩)

/-- Exact §5 monotonicity of the completion count after removing a held endpoint label. -/
theorem weight_drop {r : Nat} {mask P : VertexSet ell} (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InRange ell r) (hE : AtEndpoints mask)
    {y : Vertex ell} (hy : y ≠ .centre) (hyP : Has P y) (hex : ∃ v, Has (drop P y) v)
    (hpos : 0 < completionWeight (objectList ell r) (project mask (fun _ => true)) P) :
    completionWeight (objectList ell r) (project mask (fun _ => true)) P ≤
      completionWeight (objectList ell r) (project mask (fun _ => true)) (drop P y) := by
  obtain ⟨A,hA,hP⟩ := Replacement.completion_exists_of_positive hpos
  have subP : Subset P mask := hP ▸ hits_submask
  have hk : card P ≤ r := by
    have := project_card_le mask (fun _ => true) A
    simpa [hP,hA.2] using this
  let Q := drop P y
  have hQ : Subset Q mask := fun v h => subP v ((has_drop _ _ _).mp h).2
  have hdelta : card Q + 1 = card P := drop_card_succ hyP
  obtain ⟨v,hv⟩ := hex
  have hqpos : 0 < card Q := has_card_pos hv
  have hk₂ : 2 ≤ card P := by omega
  have hnon := completion_inject_drop (r := r) (aligned := fun _ => true) (mask := mask) hy hyP
  apply Nat.le_trans hnon
  have hC := enough_coefficient_room hm hl hr (left := leftChoice mask Q)
    (right := rightChoice hl mask Q) (fun i => leftChoice_long) hk₂ hk
    (by rw [chosenCount_eq_card hl hE hQ]; exact hdelta)
  have hc' : card Q ≤ r - 1 := by omega
  have hc'' : card Q ≤ r := by omega
  rw [completionWeight_exact hl hE hQ (r-1) hc', completionWeight_exact hl hE hQ r hc'']
  have he₁ : r - 1 - card Q = r-card P := by omega
  have he₂ : r - card Q = r-card P+1 := by omega
  rw [he₁,he₂]
  exact centerCard_step (widths hl mask Q) (canUseCentre hl mask Q) _ hC

theorem erase_endpoint {r : Nat} {mask : VertexSet ell} (hm : 0 < m)
    (hl : ∀ i, 0 < ell i) (hr : InRange ell r) (hE : AtEndpoints mask)
    {y z : Vertex ell} (hy : y ≠ .centre) (hd : y ≠ z)
    (hs : ∀ P, Has P y ∧ ¬ Has P z →
      0 < completionWeight (objectList ell r) (project mask (fun _ => true)) P →
      completionWeight (objectList ell r) (project mask (fun _ => true)) P ≤
        completionWeight (objectList ell r) (project mask (fun _ => true)) (swapLabel P y z)) :
    CompletionDominates (objectList ell r) Has
      (project mask (fun _ => true)) (project (drop mask y) (fun _ => true)) := by
  have hproject : project (drop mask y) (fun _ => true) =
      fun A => drop (project mask (fun _ => true) A) y := funext (fun A => drop_project mask _ A y)
  rw [hproject]
  intro G hG
  apply erase_completion_of_drop (vertexSets ell) (objectList ell r) (objectList_nodup _ _)
    (project mask (fun _ => true)) Has y z hd (fun P => Has P y ∧ ¬ Has P z)
    (fun P => swapLabel P y z) (fun P => drop P y)
    (fun _ => Iff.rfl) (fun P _ v => has_swapLabel P y z v)
    (fun _ _ hA hB e => swapLabel_inj hd hA hB e)
    (fun P v => has_drop P y v)
    (fun _ _ hA hB e => drop_inj hA hB e) hs
    (fun P hP hn hp => weight_drop hm hl hr hE hy hP hn hp) hG

end General.EndpointErasure
