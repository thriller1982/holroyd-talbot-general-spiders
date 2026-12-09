module


/- SPDX-License-Identifier: MIT -/
public import General.WeightedErasure

@[expose] public section

namespace General.InitialCompression

open PairSeat WeightedErasure

/-- Pairwise trace intersection, including a member paired with itself. -/
def MeetsOn {α ν : Type} (F : List α) (has : α → ν → Prop) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, Related has A B

/-- Keeping a family invariant under all permitted object shifts permits
    hiding a pivot. A member which still contains the pivot has a mate
    already in the family, and that mate cannot intersect another original
    pivot-containing member at the destination. -/
theorem stable_delete_pivot {α ν : Type} {F : List α} {has : α → ν → Prop}
    {eligible : α → Prop} {move : α → α} (src dst : ν)
    (hi : MeetsOn F has) (hs : Stable F eligible move)
    (he : ∀ A ∈ F, has A src → eligible A)
    (hexcl : ∀ A ∈ F, has A src → ¬ has A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v,
      has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v)) :
    MeetsOn F (fun A v => v ≠ src ∧ has A v) := by
  intro A hA B hB
  obtain ⟨v,hvA,hvB⟩ := hi A hA B hB
  by_cases hv : v = src
  · subst v
    have eA := he A hA hvA
    obtain ⟨u,huA,huB⟩ := hi (move A) (hs A hA eA) B hB
    rcases (hmove A hA eA u).mp huA with e | ⟨hne, hu⟩
    · exact (hexcl B hB hvB (e ▸ huB)).elim
    · exact ⟨u,⟨hne,hu⟩,hne,huB⟩
  · exact ⟨v,⟨hv,hvA⟩,hv,hvB⟩

/-- Same principle for deleting many stable pivots simultaneously. The
    destinations of the designated moves must stay visible. Stability
    refers to the same family throughout; match witnesses can be replaced
    before each deletion, so successive applications do not lose mass. -/
theorem stable_delete_pivots {α ν : Type} {F : List α} {has : α → ν → Prop}
    (pivots : List ν) (dst : ν → ν) (eligible : ν → α → Prop) (move : ν → α → α)
    (hi : MeetsOn F has)
    (hs : ∀ y ∈ pivots, Stable F (eligible y) (move y))
    (hvis : ∀ y ∈ pivots, dst y ∉ pivots)
    (he : ∀ y ∈ pivots, ∀ A ∈ F, has A y → eligible y A)
    (hexcl : ∀ y ∈ pivots, ∀ A ∈ F, has A y → ¬ has A (dst y))
    (hmove : ∀ y ∈ pivots, ∀ A ∈ F, eligible y A → ∀ v,
      has (move y A) v ↔ v = dst y ∨ (v ≠ y ∧ has A v)) :
    MeetsOn F (fun A v => v ∉ pivots ∧ has A v) := by
  induction pivots with
  | nil =>
    intro A hA B hB
    obtain ⟨v,hvA,hvB⟩ := hi A hA B hB
    exact ⟨v,⟨by simp,hvA⟩,by simp,hvB⟩
  | cons y ys ih =>
    have tail (u : ν) (hu : u ∈ ys) : u ∈ y :: ys := List.mem_cons.mpr (.inr hu)
    have hy : y ∈ y :: ys := List.mem_cons.mpr (.inl rfl)
    have left := ih (fun u hu => hs u (tail u hu))
      (fun u hu hm => hvis u (tail u hu) (tail _ hm))
      (fun u hu => he u (tail u hu)) (fun u hu => hexcl u (tail u hu))
      (fun u hu => hmove u (tail u hu))
    have moved (A : α) (hA : A ∈ F) (eA : eligible y A) (v : ν) :
        (v ∉ ys ∧ has (move y A) v) ↔
          v = dst y ∨ (v ≠ y ∧ (v ∉ ys ∧ has A v)) := by
      rw [hmove y hy A hA eA v]
      constructor
      · rintro ⟨hn,e|⟨hne,h⟩⟩
        · exact .inl e
        · exact .inr ⟨hne,hn,h⟩
      · rintro (e|⟨hne,hn,h⟩)
        · exact ⟨fun hm => hvis y hy (tail _ (e ▸ hm)), .inl e⟩
        · exact ⟨hn,.inr ⟨hne,h⟩⟩
    have one := stable_delete_pivot y (dst y) left (hs y hy)
      (fun A hA hp => he y hy A hA hp.2)
      (fun A hA hp hd => hexcl y hy A hA hp.2 hd.2) moved
    intro A hA B hB
    obtain ⟨v,⟨hyv,hysv,hvA⟩,⟨_,_,hvB⟩⟩ := one A hA B hB
    have hn : v ∉ y :: ys := fun hm =>
      (List.mem_cons.mp hm).elim hyv hysv
    exact ⟨v,⟨hn,hvA⟩,hn,hvB⟩

/-- Repeated size-preserving shifts using a shared decreasing potential.
    The list of shift indices is not ordered, and could include the same
    shift more than once. -/
theorem stabilize_all {α ν ι : Type} (indices : List ι)
    (has : α → ν → Prop) (valid : α → Prop) (potential : α → Nat)
    (src dst : ι → ν) (eligible : ι → α → Prop) (move : ι → α → α)
    (hE : ∀ i ∈ indices, ∀ A, valid A → (eligible i A ↔ has A (src i) ∧ ¬ has A (dst i)))
    (hmove : ∀ i ∈ indices, ∀ A, valid A → eligible i A → ∀ v,
      has (move i A) v ↔ v = dst i ∨ (v ≠ src i ∧ has A v))
    (hinj : ∀ i ∈ indices, ∀ A B, eligible i A → eligible i B → move i A = move i B → A = B)
    (hv : ∀ i ∈ indices, ∀ A, valid A → eligible i A → valid (move i A))
    (hdec : ∀ i ∈ indices, ∀ A, valid A → eligible i A → potential (move i A) < potential A)
    {F : List α} (hn : F.Nodup) (hF : ∀ A ∈ F, valid A) (hi : MeetsOn F has) :
    ∃ G : List α, G.Nodup ∧ G.length = F.length ∧ (∀ A ∈ G, valid A) ∧ MeetsOn G has ∧
      ∀ i ∈ indices, Stable G (eligible i) (move i) := by
  classical
  let good := fun L : List α => L.Nodup ∧ L.length = F.length ∧
    (∀ A ∈ L, valid A) ∧ MeetsOn L has
  let closed := fun L : List α => ∀ i ∈ indices, Stable L (eligible i) (move i)
  have step (L : List α) (hg : good L) (hc : ¬ closed L) :
      ∃ U, good U ∧ total L (fun _ => 1) ≤ total U (fun _ => 1) ∧
        total U potential < total L potential := by
    have ex : ∃ i ∈ indices, ¬ Stable L (eligible i) (move i) :=
      Classical.byContradiction fun h => hc (fun i him =>
        Classical.byContradiction fun hi => h ⟨i,him,hi⟩)
    obtain ⟨i,him,hi⟩ := ex
    let U := shift L (eligible i) (move i)
    have hl : U.length = L.length := List.length_map _
    have hvalid : ∀ A ∈ U, valid A :=
      shift_valid hg.2.2.1 (fun A hA ha => hv i him A (hg.2.2.1 A hA) ha)
    have hm : MeetsOn U has := shift_intersects (src i) (dst i) hg.2.2.2
      (fun A ha => hE i him A (hg.2.2.1 A ha))
      (fun A ha => hmove i him A (hg.2.2.1 A ha))
    refine ⟨U,⟨shift_nodup hg.1 (hinj i him),hl.trans hg.2.1,hvalid,hm⟩,?_,?_⟩
    · rw [total_const,total_const,hl]; exact Nat.le_refl _
    · exact shift_potential potential hi (fun A ha => hdec i him A (hg.2.2.1 A ha))
  obtain ⟨G,hG,hclosed,_⟩ := stabilize (good := good) (closed := closed)
    (fun _ => 1) potential step (show good F from ⟨hn,rfl,hF,hi⟩)
  exact ⟨G,hG.1,hG.2.1,hG.2.2.1,hG.2.2.2,hclosed⟩

/-- In a state-dependent alignment, centre-off objects may actually move
    while centre-on objects keep their vertices and instead rename the
    pivot to the destination label. Every old nonpivot membership survives.
    If no original pivot witness survives at the destination, some centre-off
    member stayed only because its shifted mate was already in the old
    family. That mate gives an old witness away from the pivot. -/
theorem align_meets {α ν : Type} {F : List α} {oldHas newHas : α → ν → Prop}
    (on eligible : α → Prop) (move : α → α) (src dst : ν)
    (hF : MeetsOn F oldHas)
    (hE : ∀ A ∈ F, eligible A ↔ ¬ on A ∧ oldHas A src)
    (hexcl : ∀ A ∈ F, oldHas A src → ¬ oldHas A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v,
      oldHas (move A) v ↔ v = dst ∨ (v ≠ src ∧ oldHas A v))
    (hkeep : ∀ A ∈ F, ∀ v, v ≠ src → oldHas A v →
      newHas (imageAt F eligible move A) v)
    (halias : ∀ A ∈ F, oldHas A src → (on A ∨ (eligible A ∧ move A ∉ F)) →
      newHas (imageAt F eligible move A) dst) :
    MeetsOn (shift F eligible move) newHas := by
  classical
  have pair {A B : α} (hA : A ∈ F) (hB : B ∈ F)
      (hp : oldHas A src) (hq : oldHas B src)
      (ha : ¬ (on A ∨ (eligible A ∧ move A ∉ F))) :
      Related newHas (imageAt F eligible move A) (imageAt F eligible move B) := by
    have he := (hE A hA).mpr ⟨fun h => ha (.inl h),hp⟩
    have hm : move A ∈ F := Classical.byContradiction fun hn => ha (.inr ⟨he, hn⟩)
    obtain ⟨v,hmA,hvB⟩ := hF (move A) hm B hB
    rcases (hmove A hA he v).mp hmA with e | ⟨hne,hvA⟩
    · exact (hexcl B hB hq (e ▸ hvB)).elim
    · exact ⟨v,hkeep A hA v hne hvA,hkeep B hB v hne hvB⟩
  intro AI hAI BI hBI
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hAI
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hBI
  obtain ⟨v,hvA,hvB⟩ := hF A hA B hB
  by_cases e : v = src
  · subst v
    by_cases pa : on A ∨ (eligible A ∧ move A ∉ F)
    · by_cases pb : on B ∨ (eligible B ∧ move B ∉ F)
      · exact ⟨dst,halias A hA hvA pa,halias B hB hvB pb⟩
      · obtain ⟨u,huB,huA⟩ := pair hB hA hvB hvA pb
        exact ⟨u,huA,huB⟩
    · exact pair hA hB hvA hvB pa
  · exact ⟨v,hkeep A hA v e hvA,hkeep B hB v e hvB⟩

#print axioms stable_delete_pivot
#print axioms stable_delete_pivots
#print axioms stabilize_all
#print axioms align_meets

end General.InitialCompression

