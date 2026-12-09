module

/-
SPDX-License-Identifier: MIT
General spider graph, with one common centre and arbitrarily long arms.
The arm indices have depth k + 1, so k = 0 is adjacent to the centre.
-/
public import Paired.Enumeration

@[expose] public section

namespace General

open PairSeat

inductive Vertex {m : Nat} (ell : Fin m → Nat) where
  | centre
  | arm (i : Fin m) (k : Fin (ell i))
  deriving DecidableEq

variable {m : Nat} {ell : Fin m → Nat}

def Edge : Vertex ell → Vertex ell → Prop
  | .centre, .centre => False
  | .centre, .arm _ k => k.val = 0
  | .arm _ k, .centre => k.val = 0
  | .arm i k, .arm j t => i = j ∧ (k.val + 1 = t.val ∨ t.val + 1 = k.val)

theorem edge_symm {u v : Vertex ell} : Edge u v ↔ Edge v u := by
  cases u <;> cases v <;> simp [Edge, eq_comm, or_comm]

theorem edge_irrefl (u : Vertex ell) : ¬ Edge u u := by
  cases u with
  | centre => exact id
  | arm i k => simp [Edge]

def armVertices (ell : Fin m → Nat) (i : Fin m) : List (Vertex ell) :=
  (indices (ell i)).map (.arm i)

theorem armVertices_nodup (ell : Fin m → Nat) (i : Fin m) :
    (armVertices ell i).Nodup := by
  apply nodup_map_on _ (nodup_indices _)
  intro k _ t _ he
  cases he
  rfl

theorem armVertices_disjoint {i j : Fin m} (hne : i ≠ j) :
    ∀ v ∈ armVertices ell i, ∀ w ∈ armVertices ell j, v ≠ w := by
  intro v hv w hw he
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hw
  cases he
  exact hne rfl

theorem arms_nodup (ell : Fin m → Nat) {xs : List (Fin m)} (hd : xs.Nodup) :
    (xs.flatMap (armVertices ell)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    have h := List.nodup_cons.mp hd
    apply List.pairwise_append.mpr
    refine ⟨armVertices_nodup ell i, ih h.2, ?_⟩
    intro v hv w hw
    obtain ⟨j, hj, hw⟩ := List.mem_flatMap.mp hw
    exact armVertices_disjoint (i := i) (j := j) (fun he => h.1 (he.symm ▸ hj)) v hv w hw

def vertices (ell : Fin m → Nat) : Listing (Vertex ell) where
  items := .centre :: (indices m).flatMap (armVertices ell)
  nodup := by
    refine List.nodup_cons.mpr ⟨?_, arms_nodup ell (nodup_indices _)⟩
    intro h
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h
    obtain ⟨k, _, hk⟩ := List.mem_map.mp hi
    cases hk
  full := by
    intro v
    cases v with
    | centre => exact List.mem_cons.mpr (.inl rfl)
    | arm i k =>
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨i, mem_indices i,
        List.mem_map.mpr ⟨k, mem_indices k, rfl⟩⟩))

abbrev VertexSet {m : Nat} (ell : Fin m → Nat) := Vertex ell → Bool

def Has (A : VertexSet ell) (v : Vertex ell) : Prop := A v = true

noncomputable def ofPredicate (p : Vertex ell → Prop) : VertexSet ell := by
  classical
  exact fun v => decide (p v)

theorem ofPredicate_has (p : Vertex ell → Prop) (v : Vertex ell) :
    Has (ofPredicate p) v ↔ p v := by
  classical
  simp [Has, ofPredicate]

theorem vertexSet_ext {A B : VertexSet ell} (h : ∀ v, Has A v ↔ Has B v) : A = B := by
  funext v
  have hv := h v
  unfold Has at hv
  cases ha : A v <;> cases hb : B v <;> simp_all

/-- An enumeration of all functions with possibly different finite codomains. -/
def dependentFunctions : {m : Nat} → {β : Fin m → Type} →
    (∀ i, Listing (β i)) → Listing ((i : Fin m) → β i)
  | 0, _, _ => {
      items := [fun i => Fin.elim0 i]
      nodup := by simp
      full := fun f => List.mem_cons.mpr (.inl (funext fun i => Fin.elim0 i)) }
  | m + 1, β, B =>
    ((B 0).prod (dependentFunctions (fun i : Fin m => B i.succ))).image
      (fun p => Fin.cases (motive := β) p.1 p.2)
      (fun f => (f 0, fun i => f i.succ))
      (fun (a, f) => by simp)
      (fun f => funext (Fin.cases (motive := fun i =>
        Fin.cases (motive := β) (f 0) (fun j => f j.succ) i = f i)
        (by simp) (fun j => by simp)))

def vertexSets (ell : Fin m → Nat) : Listing (VertexSet ell) :=
  let enc : Bool × ((i : Fin m) → Fin (ell i) → Bool) → VertexSet ell :=
    fun p v => match v with
      | .centre => p.1
      | .arm i k => p.2 i k
  let dec : VertexSet ell → Bool × ((i : Fin m) → Fin (ell i) → Bool) :=
    fun f => (f .centre, fun i k => f (.arm i k))
  (Listing.bool.prod (dependentFunctions (fun i => Listing.bool.functions (ell i)))).image enc dec
    (by rintro ⟨_,_⟩; rfl) (by intro f; funext v; cases v <;> rfl)

def Independent (A : VertexSet ell) : Prop :=
  ∀ ⦃u v⦄, Has A u → Has A v → ¬ Edge u v

def card (A : VertexSet ell) : Nat := ((vertices ell).items.filter A).length

def Subset (A B : VertexSet ell) : Prop := ∀ v, Has A v → Has B v

def MaximalIndependent (A : VertexSet ell) : Prop :=
  Independent A ∧ ∀ B, Independent B → Subset A B → A = B

def MinimumMaximalSize (ell : Fin m → Nat) (q : Nat) : Prop :=
  (∃ A : VertexSet ell, MaximalIndependent A ∧ card A = q) ∧
  ∀ A : VertexSet ell, MaximalIndependent A → q ≤ card A

def InRange (ell : Fin m → Nat) (r : Nat) : Prop :=
  1 ≤ r ∧ ∀ A : VertexSet ell, MaximalIndependent A → 2 * r ≤ card A

theorem inRange_iff {q r : Nat} (hq : MinimumMaximalSize ell q) :
    InRange ell r ↔ 1 ≤ r ∧ r ≤ q / 2 := by
  constructor
  · intro ⟨hr, h⟩
    obtain ⟨A, hA, hs⟩ := hq.1
    have := h A hA
    omega
  · intro ⟨hr, h⟩
    refine ⟨hr, fun A hA => ?_⟩
    have := hq.2 A hA
    omega

def RankIndependent (r : Nat) (A : VertexSet ell) : Prop :=
  Independent A ∧ card A = r

def Intersect (A B : VertexSet ell) : Prop := ∃ v, Has A v ∧ Has B v

def Intersecting (F : VertexSet ell → Prop) : Prop :=
  ∀ ⦃A B⦄, F A → F B → Intersect A B

noncomputable def rankSets (ell : Fin m → Nat) (r : Nat) : Listing {A : VertexSet ell // RankIndependent r A} :=
  (vertexSets ell).subtype (RankIndependent r)

def starPredicate (r : Nat) (v : Vertex ell) (A : VertexSet ell) : Prop :=
  RankIndependent r A ∧ Has A v

noncomputable def vertexStar (r : Nat) (v : Vertex ell) :
    Listing {A : VertexSet ell // starPredicate r v A} :=
  (vertexSets ell).subtype (starPredicate r v)

noncomputable def familyCard (F : VertexSet ell → Prop) : Nat :=
  count (vertexSets ell).items F

theorem vertexStar_card (r : Nat) (v : Vertex ell) :
    familyCard (starPredicate r v) = (vertexStar r v).items.length := by
  simp [familyCard, vertexStar, Listing.subtype, count_length]

/-- End of the chosen arm, at distance `ell i` from the centre. -/
def leaf (i : Fin m) (h : 0 < ell i) : Vertex ell :=
  .arm i ⟨ell i - 1, by omega⟩

def IsLeaf (v : Vertex ell) : Prop :=
  ∃ w, Edge v w ∧ ∀ t, Edge v t → t = w

def PreferredArm (ell : Fin m → Nat) (i : Fin m) : Prop :=
  (ell i % 2 = 1 ∧ ∀ j, ell j % 2 = 1 → ell i ≤ ell j) ∨
    ((∀ j, ell j % 2 = 0) ∧ ∀ j, ell j ≤ ell i)

theorem preferredArm_exists (hm : 0 < m) (ell : Fin m → Nat) :
    ∃ i, PreferredArm ell i := by
  by_cases ho : ∃ i, ell i % 2 = 1
  · let odds := (indices m).filter (fun i => ell i % 2 == 1)
    have mem_odds (i : Fin m) : i ∈ odds ↔ ell i % 2 = 1 := by
      simp [odds, List.mem_filter, mem_indices]
    have hn : odds ≠ [] := by
      obtain ⟨i, hi⟩ := ho
      have h := (mem_odds i).mpr hi
      intro he
      simp [he] at h
    obtain ⟨i, hi, hmin⟩ := exists_least_int odds hn (fun i => Int.ofNat (ell i))
    refine ⟨i, .inl ⟨(mem_odds i).mp hi, fun j hj => ?_⟩⟩
    exact Int.ofNat_le.mp (hmin j ((mem_odds j).mpr hj))
  · have hn : indices m ≠ [] := by
      intro he
      have h := mem_indices (⟨0, hm⟩ : Fin m)
      simp [he] at h
    obtain ⟨i, _, hmin⟩ := exists_least_int (indices m) hn (fun i => -Int.ofNat (ell i))
    refine ⟨i, .inr ⟨fun j => ?_, fun j => ?_⟩⟩
    · have hne : ell j % 2 ≠ 1 := fun hj => ho ⟨j, hj⟩
      have hlt : ell j % 2 < 2 := Nat.mod_lt _ (by decide)
      omega
    · have h := hmin j (mem_indices j)
      have hb : Int.ofNat (ell j) ≤ Int.ofNat (ell i) := by
        simpa only [Int.neg_neg] using Int.neg_le_neg h
      exact Int.ofNat_le.mp hb

theorem leaf_isLeaf (i : Fin m) (h : 0 < ell i) : IsLeaf (leaf i h) := by
  unfold leaf
  by_cases h1 : ell i = 1
  · refine ⟨.centre, ?_, ?_⟩
    · change ell i - 1 = 0
      omega
    · intro t ht
      cases t with
      | centre => rfl
      | arm j k =>
        obtain ⟨rfl, hk⟩ := ht
        change ell i - 1 + 1 = k.val ∨ k.val + 1 = ell i - 1 at hk
        have hlt := k.isLt
        omega
  · refine ⟨.arm i ⟨ell i - 2, by omega⟩, ⟨rfl, .inr (by change ell i - 2 + 1 = ell i - 1; omega)⟩, ?_⟩
    intro t ht
    cases t with
    | centre =>
      change ell i - 1 = 0 at ht
      omega
    | arm j k =>
      obtain ⟨rfl, hk⟩ := ht
      change ell i - 1 + 1 = k.val ∨ k.val + 1 = ell i - 1 at hk
      have hlt := k.isLt
      have he : k = (⟨ell i - 2, by omega⟩ : Fin (ell i)) :=
        Fin.ext (by change k.val = ell i - 2; omega)
      exact congrArg (Vertex.arm i) he

theorem card_eq_count (A : VertexSet ell) :
    card A = count (vertices ell).items (Has A) := by
  classical
  rw [count_length]
  have h : (fun v => decide (Has A v)) = A := by
    funext v
    cases hv : A v <;> simp [Has, hv]
  simp [card, select, h]

private theorem total_flatMap (xs : List α) (f : α → List β) (g : β → Nat) :
    total (xs.flatMap f) g = total xs (fun x => total (f x) g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change total (f x ++ xs.flatMap f) g = _
    rw [total_append, ih]
    rfl

@[simp] theorem vertex_count (ell : Fin m → Nat) :
    (vertices ell).items.length = 1 + total (indices m) ell := by
  rw [← total_one (vertices ell).items]
  change 1 + total ((indices m).flatMap (armVertices ell)) (fun _ => 1) = _
  rw [total_flatMap]
  congr 1
  apply congrArg (total (indices m))
  funext i
  simp [armVertices]

theorem card_arm_split (A : VertexSet ell) :
    card A = indicator (Has A .centre) +
      total (indices m) (fun i => count (indices (ell i)) (fun k => Has A (.arm i k))) := by
  rw [card_eq_count]
  change indicator (Has A .centre) +
    total ((indices m).flatMap (armVertices ell)) (fun v => indicator (Has A v)) = _
  rw [total_flatMap]
  congr 1
  apply congrArg (total (indices m))
  funext i
  rw [armVertices, total_map]
  rfl

def Dominating (A : VertexSet ell) : Prop :=
  ∀ v, Has A v ∨ ∃ u, Has A u ∧ Edge u v

theorem maximalIndependent_iff {A : VertexSet ell} :
    MaximalIndependent A ↔ Independent A ∧ Dominating A := by
  classical
  constructor
  · rintro ⟨hI, hM⟩
    refine ⟨hI, fun v => ?_⟩
    by_cases hv : Has A v
    · exact .inl hv
    · apply Or.inr
      apply Classical.byContradiction
      intro hno
      let B := ofPredicate (fun x => Has A x ∨ x = v)
      have hB (x) : Has B x ↔ Has A x ∨ x = v := ofPredicate_has _ _
      have hsub : Subset A B := fun x hx => (hB x).mpr (.inl hx)
      have hInd : Independent B := by
        intro u w hu hw he
        rcases (hB u).mp hu with hau | rfl <;> rcases (hB w).mp hw with haw | rfl
        · exact hI hau haw he
        · exact hno ⟨u, hau, he⟩
        · exact hno ⟨w, haw, edge_symm.mp he⟩
        · exact edge_irrefl _ he
      have he := hM B hInd hsub
      have hb := (hB v).mpr (.inr rfl)
      rw [← he] at hb
      exact hv hb
  · rintro ⟨hI, hD⟩
    refine ⟨hI, fun B hB hAB => ?_⟩
    apply vertexSet_ext
    intro v
    refine ⟨hAB v, fun hb => ?_⟩
    rcases hD v with ha | ⟨u, hu, he⟩
    · exact ha
    · exact False.elim (hB (hAB u hu) hb he)


theorem card_lt_of_ssubset {A B : VertexSet ell} (h : Subset A B) (hne : A ≠ B) :
    card A < card B := by
  classical
  rw [card_eq_count, card_eq_count]
  apply total_lt
  · intro v _
    by_cases hv : Has A v
    · simp [indicator, hv, h v hv]
    · simp [indicator, hv]
  · have hb : ¬ ∀ v, Has B v → Has A v := by
      intro hh
      exact hne (vertexSet_ext (fun v => ⟨h v, hh v⟩))
    obtain ⟨v, hB, hA⟩ : ∃ v, Has B v ∧ ¬ Has A v := by
      apply Classical.byContradiction
      intro hn
      apply hb
      intro v hv
      by_cases ha : Has A v
      · exact ha
      · exact False.elim (hn ⟨v, hv, ha⟩)
    exact ⟨v, (vertices ell).full v, by simp [indicator, hA, hB]⟩

theorem maximalIndependent_exists (ell : Fin m → Nat) :
    ∃ A : VertexSet ell, MaximalIndependent A := by
  classical
  let L := (vertexSets ell).subtype Independent
  let E : VertexSet ell := fun _ => false
  have hE : Independent E := by
    intro u v hu
    cases hu
  have hn : L.items ≠ [] := by
    intro he
    have h := L.full ⟨E, hE⟩
    simp [he] at h
  obtain ⟨A, _, hmax⟩ := exists_least_int L.items hn (fun B => -Int.ofNat (card B.val))
  refine ⟨A.val, A.property, fun B hB hs => ?_⟩
  have hb : Int.ofNat (card B) ≤ Int.ofNat (card A.val) := by
    simpa only [Int.neg_neg] using (Int.neg_le_neg (hmax ⟨B,hB⟩ (L.full ⟨B,hB⟩)))
  apply Classical.byContradiction
  intro hn
  have hlt := card_lt_of_ssubset hs hn
  exact Nat.not_lt.mpr (Int.ofNat_le.mp hb) hlt

theorem minimumMaximalSize_exists (ell : Fin m → Nat) :
    ∃ q, MinimumMaximalSize ell q := by
  classical
  let L := (vertexSets ell).subtype MaximalIndependent
  have hn : L.items ≠ [] := by
    intro he
    obtain ⟨A, hA⟩ := maximalIndependent_exists ell
    have h := L.full ⟨A, hA⟩
    simp [he] at h
  obtain ⟨A, _, hmin⟩ := exists_least_int L.items hn (fun B => Int.ofNat (card B.val))
  refine ⟨card A.val, ⟨A.val, A.property, rfl⟩, fun B hB => ?_⟩
  exact Int.ofNat_le.mp (hmin ⟨B,hB⟩ (L.full ⟨B,hB⟩))

theorem familyCard_star_mono {F : VertexSet ell → Prop} {r : Nat} {v : Vertex ell}
    (hF : ∀ A, F A → starPredicate r v A) :
    familyCard F ≤ (vertexStar r v).items.length := by
  classical
  rw [← vertexStar_card]
  apply total_mono
  intro A _
  by_cases h : F A
  · have hs := hF A h
    simp [indicator, h, hs]
  · simp [indicator, h]

/-- The selected leaf's star is a genuine intersecting family. -/
theorem star_intersecting (v : Vertex ell) (r : Nat) :
    Intersecting (starPredicate r v) := by
  intro A B hA hB
  exact ⟨v, hA.2, hB.2⟩

#print axioms edge_symm
#print axioms vertices
#print axioms vertexSets
#print axioms preferredArm_exists
#print axioms maximalIndependent_iff
#print axioms minimumMaximalSize_exists
#print axioms inRange_iff
#print axioms leaf_isLeaf

end General
