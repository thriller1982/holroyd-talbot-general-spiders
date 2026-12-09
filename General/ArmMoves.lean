module

/- SPDX-License-Identifier: MIT -/
public import General.Model

@[expose] public section

namespace General.ArmMoves

open PairSeat

variable {m : Nat} {ell : Fin m → Nat}

/-- A right rotation of the zero-based inclusive segment [a,b]. -/
def rightNat (a b k : Nat) : Nat :=
  if k = b then a else if a ≤ k ∧ k < b then k + 1 else k

/-- The inverse rotation on the same segment. -/
def leftNat (a b k : Nat) : Nat :=
  if k = a then b else if a < k ∧ k ≤ b then k - 1 else k

theorem right_lt {n a b k : Nat} (hab : a ≤ b) (hb : b < n) (hk : k < n) :
    rightNat a b k < n := by
  unfold rightNat
  split
  all_goals (try split)
  all_goals omega

theorem left_lt {n a b k : Nat} (hb : b < n) (hk : k < n) :
    leftNat a b k < n := by
  unfold leftNat
  split
  all_goals (try split)
  all_goals omega

theorem left_right {a b k : Nat} (hab : a ≤ b) : leftNat a b (rightNat a b k) = k := by
  unfold rightNat
  by_cases h : k = b
  · simp [h, leftNat]
  · by_cases s : a ≤ k ∧ k < b
    · have h1 : k + 1 ≠ a := by omega
      have h2 : a < k + 1 ∧ k + 1 ≤ b := by omega
      simp [h,s,leftNat,h1,h2]
    · have h1 : k ≠ a := by omega
      have h2 : ¬ (a < k ∧ k ≤ b) := by omega
      simp [h,s,leftNat,h1,h2]

theorem right_left {a b k : Nat} (hab : a ≤ b) : rightNat a b (leftNat a b k) = k := by
  unfold leftNat
  by_cases h : k = a
  · simp [h, rightNat]
  · by_cases s : a < k ∧ k ≤ b
    · have h1 : k - 1 ≠ b := by omega
      have h2 : a ≤ k - 1 ∧ k - 1 < b := by omega
      simp [h,s,rightNat,h1,h2]
      omega
    · have h1 : k ≠ b := by omega
      have h2 : ¬ (a ≤ k ∧ k < b) := by omega
      simp [h,s,rightNat,h1,h2]

def segment (a : Nat) (b : Fin n) (hab : a ≤ b.val) : Bijection (Fin n) :=
  ⟨fun k => ⟨rightNat a b.val k.val, right_lt hab b.isLt k.isLt⟩,
   fun k => ⟨leftNat a b.val k.val, left_lt b.isLt k.isLt⟩,
   fun _ => Fin.ext (left_right hab),
   fun _ => Fin.ext (right_left hab)⟩

def Consecutive (u v : Nat) : Prop := u + 1 = v ∨ v + 1 = u

/-- If the left endpoint is empty and the right endpoint is occupied, the
independent set can be slid right after sending that occupation to the left. -/
theorem right_independent_indices {a b u v : Nat} (hab : a < b)
    (hu : u ≠ a) (hv : v ≠ a)
    (hula : u + 1 ≠ a) (hvla : v + 1 ≠ a)
    (hup : u + 1 ≠ b) (hvp : v + 1 ≠ b)
    (hun : b + 1 ≠ u) (hvn : b + 1 ≠ v)
    (h : ¬ Consecutive u v) :
    ¬ Consecutive (rightNat a b u) (rightNat a b v) := by
  unfold Consecutive at *
  unfold rightNat
  split <;> split
  all_goals (try split)
  all_goals (try split)
  all_goals omega

/-- On the processed arm, §4 drops position b+1, the centre is removed, and
the shift acts on [0,b]. Its image avoids the insertion position b and both
neighbours. Zero is the old forbidden first vertex, not the first label. -/
theorem left_safe_at_marker {b u : Nat} (hb : 0 < b)
    (hu0 : u ≠ 0) (hub : u ≠ b) (huy : u ≠ b + 1) :
    leftNat 0 b u ≠ b ∧ ¬ Consecutive (leftNat 0 b u) b := by
  unfold leftNat Consecutive
  simp only [if_neg hu0]
  split <;> omega

theorem left_independent_indices {b u v : Nat}
    (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (huy : u ≠ b + 1) (hvy : v ≠ b + 1)
    (h : ¬ Consecutive u v) :
    ¬ Consecutive (leftNat 0 b u) (leftNat 0 b v) := by
  unfold Consecutive at *
  unfold leftNat
  simp only [if_neg hu0, if_neg hv0]
  split <;> split <;> omega

theorem first_swap_independent_indices {u v : Nat} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ¬ Consecutive u v) :
    ¬ Consecutive (rightNat 0 1 u) (rightNat 0 1 v) := by
  unfold Consecutive at *
  unfold rightNat
  split <;> split
  all_goals (try split)
  all_goals (try split)
  all_goals omega

/-- Lift an armwise bijection without identifying equal-length arms. -/
def armwise (f : ∀ i : Fin m, Bijection (Fin (ell i))) : Bijection (Vertex ell) :=
  ⟨fun v => match v with | .centre => .centre | .arm i k => .arm i ((f i).f k),
   fun v => match v with | .centre => .centre | .arm i k => .arm i ((f i).inv k),
   fun v => by cases v with
     | centre => rfl
     | arm i k => exact congrArg (Vertex.arm i) ((f i).left k),
   fun v => by cases v with
     | centre => rfl
     | arm i k => exact congrArg (Vertex.arm i) ((f i).right k)⟩

def inArm (i : Fin m) (e : Bijection (Fin (ell i))) :
    ∀ j : Fin m, Bijection (Fin (ell j)) :=
  fun j => if h : i = j then h ▸ e else Bijection.identity

@[simp] theorem inArm_same (i : Fin m) (e : Bijection (Fin (ell i))) : inArm i e i = e := by
  simp [inArm]

theorem inArm_other {i j : Fin m} (e : Bijection (Fin (ell i))) (h : i ≠ j) :
    inArm i e j = Bijection.identity := by simp [inArm,h]

def push (e : Bijection (Vertex ell)) (A : VertexSet ell) : VertexSet ell :=
  fun v => A (e.inv v)

@[simp] theorem has_push (e : Bijection (Vertex ell)) (A : VertexSet ell) (v : Vertex ell) :
    Has (push e A) (e.f v) ↔ Has A v := by simp [Has,push,e.left]

theorem push_card (e : Bijection (Vertex ell)) (A : VertexSet ell) :
    card (push e A) = card A := by
  rw [card_eq_count, card_eq_count]
  exact (vertices ell).count_image e.inv e.f e.right e.left (Has A)

theorem push_inverse (e : Bijection (Vertex ell)) (A : VertexSet ell) :
    push e.symm (push e A) = A := by
  funext v
  exact congrArg A (e.left v)

noncomputable def drop (A : VertexSet ell) (v : Vertex ell) : VertexSet ell :=
  ofPredicate (fun x => Has A x ∧ x ≠ v)

noncomputable def insert (A : VertexSet ell) (v : Vertex ell) : VertexSet ell :=
  ofPredicate (fun x => Has A x ∨ x = v)

@[simp] theorem has_drop (A : VertexSet ell) (v x : Vertex ell) :
    Has (drop A v) x ↔ Has A x ∧ x ≠ v := ofPredicate_has _ _

@[simp] theorem has_insert (A : VertexSet ell) (v x : Vertex ell) :
    Has (insert A v) x ↔ Has A x ∨ x = v := ofPredicate_has _ _

theorem card_drop {A : VertexSet ell} {v : Vertex ell} (hv : Has A v) :
    card (drop A v) + 1 = card A := by
  rw [card_eq_count, card_eq_count,
      ← count_once (vertices ell).nodup ((vertices ell).full v)]
  unfold count
  rw [← total_add]
  apply total_congr_on
  intro x _
  by_cases hx : x = v
  · subst x
    simp [indicator, hv, has_drop]
  · have hh := indicator_congr (has_drop A v x)
    rw [hh, indicator_congr (show Has A x ∧ x ≠ v ↔ Has A x from
      ⟨And.left, fun ha => ⟨ha,hx⟩⟩)]
    have hz : indicator (x = v) = 0 := if_neg hx
    rw [hz, Nat.add_zero]

theorem card_insert {A : VertexSet ell} {v : Vertex ell} (hv : ¬ Has A v) :
    card (insert A v) = card A + 1 := by
  rw [card_eq_count, card_eq_count,
      ← count_once (vertices ell).nodup ((vertices ell).full v)]
  unfold count
  rw [← total_add]
  apply total_congr_on
  intro x _
  by_cases hx : x = v
  · subst x
    simp [indicator, hv, has_insert]
  · have hh := indicator_congr (has_insert A v x)
    rw [hh, indicator_congr (show Has A x ∨ x = v ↔ Has A x from
      ⟨fun h => h.elim id (fun e => False.elim (hx e)), Or.inl⟩)]
    have hz : indicator (x = v) = 0 := if_neg hx
    rw [hz, Nat.add_zero]

theorem drop_insert {A : VertexSet ell} {v : Vertex ell} (hv : ¬ Has A v) :
    drop (insert A v) v = A := by
  apply vertexSet_ext
  intro x
  by_cases h : x = v
  · subst x; simp [hv]
  · simp [h]

theorem insert_drop {A : VertexSet ell} {v : Vertex ell} (hv : Has A v) :
    insert (drop A v) v = A := by
  apply vertexSet_ext
  intro x
  by_cases h : x = v
  · subst x; simp [hv]
  · simp [h]

theorem independent_drop {A : VertexSet ell} {v : Vertex ell} (h : Independent A) :
    Independent (drop A v) := by
  intro u w hu hw
  exact h ((has_drop _ _ _).mp hu).1 ((has_drop _ _ _).mp hw).1

theorem independent_insert {A : VertexSet ell} {v : Vertex ell} (h : Independent A)
    (hv : ∀ x, Has A x → ¬ Edge v x) : Independent (insert A v) := by
  intro u w hu hw he
  rcases (has_insert _ _ _).mp hu with hau | heu
  · rcases (has_insert _ _ _).mp hw with haw | hew
    · exact h hau haw he
    · subst w; exact hv u hau (edge_symm.mp he)
  · subst u
    rcases (has_insert _ _ _).mp hw with haw | hew
    · exact hv w haw he
    · subst w; exact edge_irrefl _ he

/-- Translating the index-zero exclusion from original centre membership. -/
theorem not_first_with_centre {A : VertexSet ell} (hA : Independent A)
    (hc : Has A .centre) (i : Fin m) {k : Fin (ell i)}
    (hk : Has A (.arm i k)) : k.val ≠ 0 :=
  fun h => hA hc hk h

/-- A graph set omitting the centre is independent precisely if each
selected arm is internally independent; arms are not adjacent to each other. -/
theorem independent_without_centre {A : VertexSet ell} (hc : ¬ Has A .centre)
    (h : ∀ i : Fin m, ∀ k t : Fin (ell i), Has A (.arm i k) → Has A (.arm i t) →
      ¬ Consecutive k.val t.val) : Independent A := by
  intro u v hu hv he
  cases u with
  | centre => exact hc hu
  | arm i k =>
    cases v with
    | centre => exact hc hv
    | arm j t =>
      obtain ⟨rfl, ht⟩ := he
      exact h i k t hu hv ht

def translateCentredArm (ell : Fin m → Nat) (i : Fin m) : Bijection (Fin (ell i)) :=
  if h : 3 ≤ ell i then segment 0 ⟨1,by omega⟩ (Nat.zero_le _)
  else Bijection.identity

/-- Simultaneous shift of the second point to the first on the long arms. -/
def uncentreTransport (ell : Fin m → Nat) : Bijection (Vertex ell) :=
  armwise (translateCentredArm ell)

/-- Removes the centre and performs the simultaneous shifts of §3. -/
noncomputable def uncentre (A : VertexSet ell) : VertexSet ell :=
  push (uncentreTransport ell) (drop A .centre)

theorem uncentre_card {A : VertexSet ell} (hc : Has A .centre) :
    card (uncentre A) + 1 = card A := by
  rw [uncentre, push_card]
  exact card_drop hc

theorem uncentre_injective {A B : VertexSet ell} (ha : Has A .centre) (hb : Has B .centre) :
    uncentre A = uncentre B → A = B := by
  intro he
  have hh := congrArg (push (uncentreTransport ell).symm) he
  change push (uncentreTransport ell).symm (push (uncentreTransport ell) (drop A .centre)) =
    push (uncentreTransport ell).symm (push (uncentreTransport ell) (drop B .centre)) at hh
  simp only [push_inverse] at hh
  have hi := congrArg (fun x => insert x .centre) hh
  simpa only [insert_drop ha, insert_drop hb] using hi

theorem uncentre_noCentre (A : VertexSet ell) : ¬ Has (uncentre A) .centre := by
  change ¬ Has (drop A .centre) .centre
  simp

theorem uncentre_independent {A : VertexSet ell} (hA : Independent A) (hc : Has A .centre) :
    Independent (uncentre A) := by
  apply independent_without_centre (uncentre_noCentre A)
  intro i x y hx hy
  let e := translateCentredArm ell i
  let u := e.inv x
  let v := e.inv y
  have hu : Has A (.arm i u) := ((has_drop _ _ _).mp hx).1
  have hv : Has A (.arm i v) := ((has_drop _ _ _).mp hy).1
  have h : ¬ Consecutive u.val v.val := fun he => hA hu hv ⟨rfl,he⟩
  have h1 : e.f u = x := e.right x
  have h2 : e.f v = y := e.right y
  rw [← h1, ← h2]
  by_cases longer : 3 ≤ ell i
  · change ¬ Consecutive ((translateCentredArm ell i).f u).val ((translateCentredArm ell i).f v).val
    rw [translateCentredArm, dif_pos longer]
    exact first_swap_independent_indices (not_first_with_centre hA hc i hu)
      (not_first_with_centre hA hc i hv) h
  · change ¬ Consecutive ((translateCentredArm ell i).f u).val ((translateCentredArm ell i).f v).val
    rwa [translateCentredArm, dif_neg longer]

theorem independent_push {A : VertexSet ell} {e : Bijection (Vertex ell)}
    (ok : ∀ u v, Has A u → Has A v → ¬ Edge (e.f u) (e.f v)) :
    Independent (push e A) := by
  intro u v hu hv he
  apply ok (e.inv u) (e.inv v) hu hv
  simpa only [e.right] using he

theorem rightNat_nonzero {a b k : Nat} (ha : 0 < a) (hk : k ≠ 0) :
    rightNat a b k ≠ 0 := by
  unfold rightNat
  split
  all_goals (try split)
  all_goals omega

/-- The state-preserving right slide in §4 is a genuine bijective transport
of vertex subsets, with the original selected right endpoint put at a.
For the no-centre state use a=0, for the centre state a=1. -/
def slideRight (i : Fin m) (a : Nat) (b : Fin (ell i)) (hab : a ≤ b.val)
    (A : VertexSet ell) : VertexSet ell :=
  push (armwise (inArm i (segment a b hab))) A

theorem slideRight_independent {i : Fin m} {a : Nat} {b : Fin (ell i)}
    (hab : a < b.val) {A : VertexSet ell} (hA : Independent A)
    (hb : Has A (.arm i b))
    (hf : ∀ k : Fin (ell i), Has A (.arm i k) → k.val ≠ a ∧ k.val + 1 ≠ a)
    (hca : Has A .centre → 0 < a) :
    Independent (slideRight i a b (Nat.le_of_lt hab) A) := by
  let e := segment a b (Nat.le_of_lt hab)
  let d := inArm i e
  have moveOk (j : Fin m) (k : Fin (ell j))
      (hc : Has A .centre) (hk : Has A (.arm j k)) :
      ((d j).f k).val ≠ 0 := by
    by_cases h : i = j
    · subst j
      rw [show d i = e from inArm_same i e]
      exact rightNat_nonzero (hca hc) (not_first_with_centre hA hc i hk)
    · rw [show d j = Bijection.identity from inArm_other e h]
      exact not_first_with_centre hA hc j hk
  apply independent_push
  intro u v hu hv he
  cases u with
  | centre =>
    cases v with
    | centre => exact he
    | arm j k => exact moveOk j k hu hv he
  | arm j k =>
    cases v with
    | centre => exact moveOk j k hv hu he
    | arm j' t =>
      change j = j' ∧ Consecutive ((d j).f k).val ((d j').f t).val at he
      obtain ⟨rfl, ht⟩ := he
      by_cases h : i = j
      · subst j
        rw [show d i = e from inArm_same i e] at ht
        change Consecutive (rightNat a b.val k.val) (rightNat a b.val t.val) at ht
        have hn (z : Fin (ell i)) (hz : Has A (.arm i z)) : z.val + 1 ≠ b.val :=
          fun hh => hA hz hb ⟨rfl, .inl hh⟩
        have hp (z : Fin (ell i)) (hz : Has A (.arm i z)) : b.val + 1 ≠ z.val :=
          fun hh => hA hb hz ⟨rfl, .inl hh⟩
        exact right_independent_indices hab (hf k hu).1 (hf t hv).1 (hf k hu).2 (hf t hv).2
          (hn k hu) (hn t hv) (hp k hu) (hp t hv)
          (fun hh => hA hu hv ⟨rfl,hh⟩) ht
      · rw [show d j = Bijection.identity from inArm_other e h] at ht
        exact hA hu hv ⟨rfl,ht⟩

theorem slideRight_rank {r : Nat} {i : Fin m} {a : Nat} {b : Fin (ell i)}
    (hab : a < b.val) {A : VertexSet ell} (hA : RankIndependent r A)
    (hb : Has A (.arm i b))
    (hf : ∀ k : Fin (ell i), Has A (.arm i k) → k.val ≠ a ∧ k.val + 1 ≠ a)
    (hca : Has A .centre → 0 < a) :
    RankIndependent r (slideRight i a b (Nat.le_of_lt hab) A) := by
  refine ⟨slideRight_independent hab hA.1 hb hf hca, ?_⟩
  rw [slideRight, push_card]
  exact hA.2

theorem slideRight_trace_endpoint {i : Fin m} {a : Nat} {b : Fin (ell i)}
    (hab : a ≤ b.val) {A : VertexSet ell} (hb : Has A (.arm i b)) :
    Has (slideRight i a b hab A) (.arm i ⟨a, Nat.lt_of_le_of_lt hab b.isLt⟩) := by
  let e := armwise (inArm i (segment a b hab))
  have he : e.f (.arm i b) = .arm i ⟨a, Nat.lt_of_le_of_lt hab b.isLt⟩ := by
    change Vertex.arm i ((inArm i (segment a b hab) i).f b) = _
    rw [inArm_same]
    exact congrArg (Vertex.arm i) (Fin.ext (by change rightNat a b.val b.val = a; simp [rightNat]))
  change Has (push e A) (.arm i _)
  exact he ▸ (has_push e A (.arm i b)).mpr hb

/-- For the marked transform, use the inverse segment rotation on the
chosen arm and the usual centre-state translation on every other arm. -/
def markMotion (i : Fin m) (b : Fin (ell i)) : ∀ j, Bijection (Fin (ell j)) :=
  fun j => if h : i = j then h ▸ (segment 0 b (Nat.zero_le _)).symm
    else translateCentredArm ell j

@[simp] theorem markMotion_same (i : Fin m) (b : Fin (ell i)) :
    markMotion i b i = (segment 0 b (Nat.zero_le _)).symm := by
  simp [markMotion]

theorem markMotion_other {i j : Fin m} (b : Fin (ell i)) (h : i ≠ j) :
    markMotion i b j = translateCentredArm ell j := by simp [markMotion,h]

def pivot (b : Fin n) (hy : b.val + 1 < n) : Fin n :=
  ⟨b.val + 1, hy⟩

noncomputable def markBase (i : Fin m) (b : Fin (ell i)) (hy : b.val + 1 < ell i)
    (A : VertexSet ell) : VertexSet ell :=
  push (armwise (markMotion i b)) (drop (drop A .centre) (.arm i (pivot b hy)))

noncomputable def markPlace (i : Fin m) (b : Fin (ell i)) (hy : b.val + 1 < ell i)
    (A : VertexSet ell) : VertexSet ell :=
  insert (markBase i b hy A) (.arm i b)

theorem markBase_noCentre (i : Fin m) (b : Fin (ell i)) (hy : b.val + 1 < ell i)
    (A : VertexSet ell) : ¬ Has (markBase i b hy A) .centre := by
  change ¬ Has (drop (drop A .centre) (.arm i (pivot b hy))) .centre
  simp

theorem markBase_original {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i}
    {A : VertexSet ell} {j : Fin m} {k : Fin (ell j)}
    (hk : Has (markBase i b hy A) (.arm j k)) :
    Has A (.arm j ((markMotion i b j).inv k)) ∧
      Vertex.arm j ((markMotion i b j).inv k) ≠ .arm i (pivot b hy) := by
  have hh := (has_drop _ _ _).mp hk
  exact ⟨((has_drop _ _ _).mp hh.1).1,hh.2⟩

theorem markBase_independent {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i}
    {A : VertexSet ell} (hA : Independent A) (hc : Has A .centre) :
    Independent (markBase i b hy A) := by
  apply independent_without_centre (markBase_noCentre i b hy A)
  intro j x y hx hy'
  let e := markMotion i b j
  let u := e.inv x
  let v := e.inv y
  have hoU : Has A (.arm j u) ∧ Vertex.arm j u ≠ .arm i (pivot b hy) := markBase_original hx
  have hoV : Has A (.arm j v) ∧ Vertex.arm j v ≠ .arm i (pivot b hy) := markBase_original hy'
  have hn : ¬ Consecutive u.val v.val := fun he => hA hoU.1 hoV.1 ⟨rfl,he⟩
  have h1 : e.f u = x := e.right x
  have h2 : e.f v = y := e.right y
  rw [← h1, ← h2]
  by_cases h : i = j
  · subst j
    rw [show e = (segment 0 b (Nat.zero_le _)).symm from markMotion_same i b]
    have hup : u.val ≠ b.val + 1 := fun hh =>
      hoU.2 (congrArg (Vertex.arm i) (Fin.ext hh))
    have hvp : v.val ≠ b.val + 1 := fun hh =>
      hoV.2 (congrArg (Vertex.arm i) (Fin.ext hh))
    exact left_independent_indices (not_first_with_centre hA hc i hoU.1)
      (not_first_with_centre hA hc i hoV.1) hup hvp hn
  · rw [show e = translateCentredArm ell j from markMotion_other b h]
    by_cases h3 : 3 ≤ ell j
    · rw [translateCentredArm, dif_pos h3]
      exact first_swap_independent_indices (not_first_with_centre hA hc j hoU.1)
        (not_first_with_centre hA hc j hoV.1) hn
    · rwa [translateCentredArm, dif_neg h3]

theorem markBase_safe {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i}
    {A : VertexSet ell} (hb : 0 < b.val) (hA : Independent A) (hc : Has A .centre)
    (hp : Has A (.arm i (pivot b hy))) :
    ¬ Has (markBase i b hy A) (.arm i b) ∧
      ∀ v, Has (markBase i b hy A) v → ¬ Edge (.arm i b) v := by
  have aux (k : Fin (ell i)) (hk : Has (markBase i b hy A) (.arm i k)) :
      k.val ≠ b.val ∧ ¬ Consecutive k.val b.val := by
    let e := markMotion i b i
    let u := e.inv k
    have hu : Has A (.arm i u) ∧ Vertex.arm i u ≠ .arm i (pivot b hy) := markBase_original hk
    have hk' : e.f u = k := e.right k
    rw [← hk', show e = (segment 0 b (Nat.zero_le _)).symm from markMotion_same i b]
    have hup : u.val ≠ b.val + 1 := fun hh =>
      hu.2 (congrArg (Vertex.arm i) (Fin.ext hh))
    have hub : u.val ≠ b.val := by
      intro he
      have hh : u = b := Fin.ext he
      have hbb : Has A (.arm i b) := by simpa only [hh] using hu.1
      exact hA hbb hp ⟨rfl,.inl rfl⟩
    exact left_safe_at_marker hb (not_first_with_centre hA hc i hu.1) hub hup
  refine ⟨fun h => (aux b h).1 rfl, ?_⟩
  intro v hv he
  cases v with
  | centre => exact (markBase_noCentre i b hy A) hv
  | arm j k =>
    obtain ⟨rfl, hk⟩ := he
    exact (aux k hv).2 (Or.symm hk)

theorem markPlace_independent {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i}
    {A : VertexSet ell} (hb : 0 < b.val) (hA : Independent A) (hc : Has A .centre)
    (hp : Has A (.arm i (pivot b hy))) : Independent (markPlace i b hy A) :=
  independent_insert (markBase_independent hA hc) (markBase_safe hb hA hc hp).2

theorem markPlace_card {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i}
    {A : VertexSet ell} (hb : 0 < b.val) (hA : Independent A) (hc : Has A .centre)
    (hp : Has A (.arm i (pivot b hy))) : card (markPlace i b hy A) + 1 = card A := by
  rw [markPlace, card_insert (markBase_safe hb hA hc hp).1, markBase,push_card]
  have h : Has (drop A .centre) (.arm i (pivot b hy)) := by simp [hp]
  rw [card_drop h, card_drop hc]

theorem markPlace_noCentre (i : Fin m) (b : Fin (ell i)) (hy : b.val + 1 < ell i)
    (A : VertexSet ell) : ¬ Has (markPlace i b hy A) .centre := by
  rw [markPlace, has_insert]
  intro hx
  rcases hx with hx | hx
  · exact (markBase_noCentre i b hy A) hx
  · cases hx

theorem markPlace_hasMarker (i : Fin m) (b : Fin (ell i)) (hy : b.val + 1 < ell i)
    (A : VertexSet ell) : Has (markPlace i b hy A) (.arm i b) := by
  simp [markPlace]

noncomputable def recoverMark (i : Fin m) (b : Fin (ell i)) (hy : b.val + 1 < ell i)
    (T : VertexSet ell) : VertexSet ell :=
  insert (insert (push (armwise (markMotion i b)).symm (drop T (.arm i b)))
    (.arm i (pivot b hy))) .centre

/-- Hence when a new vertex is added after this step, specifying that added
vertex determines the source set uniquely (delete it, then use recoverMark). -/
theorem recoverMark_markPlace {i : Fin m} {b : Fin (ell i)} {hy : b.val + 1 < ell i}
    {A : VertexSet ell} (hb : 0 < b.val) (hA : Independent A) (hc : Has A .centre)
    (hp : Has A (.arm i (pivot b hy))) :
    recoverMark i b hy (markPlace i b hy A) = A := by
  rw [recoverMark, markPlace, drop_insert (markBase_safe hb hA hc hp).1, markBase,
      push_inverse, insert_drop (by simp [hp]), insert_drop hc]

end General.ArmMoves

