module

/- SPDX-License-Identifier: MIT -/
/-
Finite convolution argument adapted from thriller1982's MIT
Uniform/LeafFormula.lean; now independently indexed arm lengths.
-/
public import General.GraphCounts
public import General.WeightedErasure
public import General.LeafPolynomial

@[expose] public section

namespace General.GraphLeafWeights
open PairSeat GraphCounts PathFacts
open LeafPolynomial (Poly path conv sum one shift plus)
variable {m : Nat}

noncomputable def pathCard (n q : Nat) : Nat :=
  count (propWords n).items (fun A => PathIndependent A ∧ count (indices n) A = q)

private noncomputable def tableRank {w : Fin m → Nat} (A : (i : Fin m) → Fin (w i) → Prop) : Nat :=
  total (indices m) (fun i => count (indices (w i)) (A i))

private def tableValid {w : Fin m → Nat} (A : (i : Fin m) → Fin (w i) → Prop) : Prop :=
  ∀ i, PathIndependent (A i)

private theorem tableRank_succ (w : Fin (m+1) → Nat) (a : Fin (w 0) → Prop)
    (A : (i : Fin m) → Fin (w i.succ) → Prop) :
    tableRank (Fin.cases (motive := fun i => Fin (w i) → Prop) a A) =
      count (indices (w 0)) a + tableRank A := by
  unfold tableRank
  change count (indices (w 0)) (Fin.cases (motive := fun i => Fin (w i) → Prop) a A 0) +
    total ((indices m).map Fin.succ)
      (fun i => count (indices (w i)) (Fin.cases (motive := fun i => Fin (w i) → Prop) a A i)) = _
  rw [total_map]
  simp

private theorem tableValid_succ (w : Fin (m+1) → Nat) (a : Fin (w 0) → Prop)
    (A : (i : Fin m) → Fin (w i.succ) → Prop) :
    tableValid (Fin.cases (motive := fun i => Fin (w i) → Prop) a A) ↔
      PathIndependent a ∧ tableValid A := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i => by simpa using h i.succ⟩
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h.1
    · simpa using h.2 j

theorem forestCard_succ (w : Fin (m+1) → Nat) (q : Nat) :
    forestCard w q =
      total (indices (q+1)) (fun k => pathCard (w 0) k.val *
        forestCard (fun i : Fin m => w i.succ) (q-k.val)) := by
  classical
  let L := (propWords (w 0)).items
  let T := (dependentFunctions (fun i : Fin m => propWords (w i.succ))).items
  let tail := fun i : Fin m => w i.succ
  let K := q+1
  let O := Listing.fin K
  let size (a : Fin (w 0) → Prop) := count (indices (w 0)) a
  let p (a : Fin (w 0) → Prop) := PathIndependent a ∧ size a ≤ q
  let LL := select L p
  let rk (a : Fin (w 0) → Prop) := if h : size a ≤ q then
    (⟨size a, by omega⟩ : Fin K) else 0
  have hrk {a : Fin (w 0) → Prop} (ha : size a ≤ q) : (rk a).val = size a := by
    simp [rk, ha]
  have hrk_eq {a : Fin (w 0) → Prop} {k : Fin K} (ha : size a ≤ q) :
      rk a = k ↔ size a = k.val := by
    rw [← hrk ha]
    exact ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  let rowIntro (a : Fin (w 0) → Prop) (A : (i : Fin m) → Fin (w i.succ) → Prop) :=
    Fin.cases (motive := fun i => Fin (w i) → Prop) a A
  change count ((CountingPair L T).map (fun c => rowIntro c.1 c.2))
    (fun A => tableValid A ∧ tableRank A = q) = _
  unfold count
  rw [total_map, total_countingPair]
  have row (a : Fin (w 0) → Prop) : total T (fun A => indicator
      (tableValid (rowIntro a A) ∧ tableRank (rowIntro a A) = q)) =
      indicator (p a) * forestCard tail (q-size a) := by
    by_cases h : p a
    · rw [show indicator (p a) = 1 by simp only [indicator, if_pos h], Nat.one_mul]
      apply count_congr
      intro A _
      dsimp [rowIntro]
      rw [tableValid_succ, tableRank_succ]
      change (PathIndependent a ∧ tableValid A) ∧ size a + tableRank A = q
        ↔ tableValid A ∧ tableRank A = q-size a
      have ha := h.1
      have hb := h.2
      constructor
      · intro hh
        exact ⟨hh.1.2, by omega⟩
      · intro hh
        exact ⟨⟨ha,hh.1⟩,by omega⟩
    · rw [show indicator (p a) = 0 by simp only [indicator, if_neg h], Nat.zero_mul]
      apply count_zero
      intro A _ hA
      dsimp [rowIntro] at hA
      rw [tableValid_succ, tableRank_succ] at hA
      have hs : size a + tableRank A = q := hA.2
      exact h ⟨hA.1.1, by omega⟩
  change total L (fun a => total T (fun A => indicator
      (tableValid (rowIntro a A) ∧ tableRank (rowIntro a A) = q))) = _
  rw [total_congr_on (fun a _ => row a), ← total_select]
  change total LL (fun a => forestCard tail (q-size a)) = _
  rw [WeightedErasure.total_split_weighted_fibres O.nodup rk (fun a _ => O.full (rk a))]
  apply total_congr_on
  intro k _
  have he (a : Fin (w 0) → Prop) :
      a ∈ select LL (fun a => k = rk a) ↔ a ∈ select L (fun a => PathIndependent a ∧ size a = k.val) := by
    simp only [LL, mem_select]
    constructor
    · intro ⟨⟨ha, hp⟩, hk⟩
      exact ⟨ha,hp.1,(hrk_eq hp.2).mp hk.symm⟩
    · intro ⟨ha,hv,hk⟩
      have hq : size a ≤ q := by have := k.isLt; omega
      exact ⟨⟨ha,hv,hq⟩,((hrk_eq hq).mpr hk).symm⟩
  have perm := perm_of_mem_iff (nodup_select (nodup_select (propWords (w 0)).nodup _) _)
    (nodup_select (propWords (w 0)).nodup _) he
  rw [total_perm perm]
  have hh : total (select L (fun a => PathIndependent a ∧ size a = k.val))
      (fun a => forestCard tail (q-size a)) =
      total (select L (fun a => PathIndependent a ∧ size a = k.val))
      (fun _ => forestCard tail (q-k.val)) := by
    apply total_congr_on
    intro a ha
    rw [(mem_select.mp ha).2.2]
  rw [hh,total_const, ← count_length]
  rfl

theorem forestCard_zero (w : Fin 0 → Nat) (q : Nat) :
    forestCard w q = if q = 0 then 1 else 0 := by
  change count [fun i => Fin.elim0 i] (fun B => tableValid B ∧ tableRank B = q) = _
  have h : tableValid (w := w) (fun i => Fin.elim0 i) ↔ True :=
    ⟨fun _ => trivial, fun _ i => Fin.elim0 i⟩
  simp [count, total, tableRank, indices, indicator, h, eq_comm]

private theorem cast_total_indices (f : Nat → Nat) (n : Nat) :
    (total (indices n) (fun i => f i.val) : Int) = sum (fun i => (f i : Int)) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [LeafPolynomial.sum_front]
    change Int.ofNat (f 0 + total ((indices n).map Fin.succ) (fun i => f i.val)) = _
    rw [total_map]
    change ((f 0 + total (indices n) (fun i => f (i.val+1)) : Nat) : Int) = _
    rw [Int.natCast_add, ih (fun i => f (i+1))]

theorem forestCard_conv (w : Fin (m+1) → Nat) (q : Nat) :
    (forestCard w q : Int) =
      conv (fun k => (pathCard (w 0) k : Int))
        (fun k => (forestCard (fun i : Fin m => w i.succ) k : Int)) q := by
  rw [forestCard_succ]
  unfold conv
  rw [cast_total_indices (fun k => pathCard (w 0) k *
    forestCard (fun i : Fin m => w i.succ) (q-k))]
  simp only [Int.natCast_mul]

private theorem count_bij_filter {α β : Type} (L : Listing α) (R : Listing β)
    (p : α → Prop) (q : β → Prop) (f : α → β)
    (inj : ∀ a b, f a = f b → a = b)
    (hs : ∀ b, q b ↔ ∃ a, p a ∧ f a = b) :
    count L.items p = count R.items q := by
  let LL := select L.items p
  let RR := select R.items q
  have hp : (LL.map f).Perm RR := by
    apply perm_of_mem_iff (nodup_map_on _ (nodup_select L.nodup _) (fun a _ b _ he => inj a b he))
      (nodup_select R.nodup _)
    intro b
    simp only [LL, RR, List.mem_map, mem_select, Listing.full, true_and]
    exact (hs b).symm
  rw [count_length, count_length]
  simpa only [LL, RR, List.length_map] using hp.length_eq

private theorem pathSplitCount {α : Type} (L : List α) (P Q : α → Prop) :
    count L P = count L (fun A => P A ∧ ¬ Q A) + count L (fun A => P A ∧ Q A) := by
  classical
  unfold count
  rw [← total_add]
  apply total_congr_on
  intro a _
  by_cases hp : P a <;> by_cases hq : Q a <;> simp [indicator, hp, hq]

private theorem prefix_ind_iff {n : Nat} (head : Prop) (a : Fin n → Prop) :
    PathIndependent (pathPrefix head a) ↔
      PathIndependent a ∧ (head → ∀ j, j.val = 0 → ¬ a j) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hEq : pathTail (pathPrefix head a) = a := funext (pathPrefix_tail head a)
      have hh := pathTail_independent h
      rw [hEq] at hh
      exact hh
    · intro hH j hj ha
      have hin : pathPrefix head a 0 := (pathPrefix_head head a).symm ▸ hH
      have hj' : pathPrefix head a j.succ := (pathPrefix_tail head a j).symm ▸ ha
      have hc : closePath (0 : Fin (n+1)) j.succ := by
        unfold closePath
        simp [Fin.val_succ, hj]
      have hv := congrArg Fin.val (h _ _ hin hj' hc)
      simp at hv
  · rintro ⟨hI, hfront⟩
    intro u v
    refine Fin.cases ?_ (fun u' => ?_) u
    · refine Fin.cases (by intro; intro; intro; rfl) (fun v' hu hv hc => ?_) v
      have hc' : v'.val = 0 := by
        unfold closePath at hc
        simp only [Fin.val_zero, Fin.val_succ] at hc
        omega
      exact (hfront ((pathPrefix_head head a) ▸ hu) v' hc'
        ((pathPrefix_tail head a v') ▸ hv)).elim
    · refine Fin.cases ?_ (fun v' hu hv hc => ?_) v
      · intro hu hv hc
        have hc' : u'.val = 0 := by
          unfold closePath at hc
          simp only [Fin.val_zero, Fin.val_succ] at hc
          omega
        exact (hfront ((pathPrefix_head head a) ▸ hv) u' hc'
          ((pathPrefix_tail head a u') ▸ hu)).elim
      · have hc' : closePath u' v' := by
          unfold closePath at *
          simp only [Fin.val_succ] at hc
          omega
        rw [hI u' v' ((pathPrefix_tail head a u') ▸ hu) ((pathPrefix_tail head a v') ▸ hv) hc']

private theorem tail_prefix {n : Nat} (b : Prop) (A : Fin n → Prop) :
    pathTail (pathPrefix b A) = A := funext (pathPrefix_tail b A)

private theorem prefix_tail {n : Nat} (A : Fin (n+1) → Prop) :
    pathPrefix (A 0) (pathTail A) = A := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · exact pathPrefix_head _ _
  · exact pathPrefix_tail _ _ _

private theorem pathCard_head_off (n q : Nat) :
    count (propWords (n+1)).items
      (fun A => (PathIndependent A ∧ count (indices (n+1)) A = q) ∧ ¬ A 0) =
      pathCard n q := by
  symm
  unfold pathCard
  apply count_bij_filter _ _ _ _ (pathPrefix False)
  · intro a b h
    simpa only [tail_prefix] using congrArg pathTail h
  · intro a
    constructor
    · rintro ⟨⟨hi, hq⟩, h⟩
      have hh := path_count_split a
      rw [show indicator (a 0) = 0 by simp [indicator, h], Nat.zero_add] at hh
      refine ⟨pathTail a, ⟨pathTail_independent hi, hh.symm.trans hq⟩, ?_⟩
      rw [← show a 0 = False from propext (iff_false_intro h), prefix_tail]
    · rintro ⟨a, ⟨hi, hr⟩, rfl⟩
      refine ⟨⟨(prefix_ind_iff False a).mpr ⟨hi, fun h => h.elim⟩, ?_⟩, ?_⟩
      · rw [pathPrefix_count, hr]
        simp [indicator]
      · simp [pathPrefix_head]

private theorem pathCard_head_on (n q : Nat) :
    count (propWords (n+2)).items
      (fun A => (PathIndependent A ∧ count (indices (n+2)) A = q+1) ∧ A 0) =
      pathCard n q := by
  symm
  unfold pathCard
  apply count_bij_filter _ _ _ _ (fun b => pathPrefix True (pathPrefix False b))
  · intro a b h
    have hh := congrArg (fun x => pathTail (pathTail x)) h
    simpa only [tail_prefix] using hh
  · intro a
    constructor
    · rintro ⟨⟨hi, hq⟩, h⟩
      have hI : PathIndependent (pathTail a) := pathTail_independent hi
      have he := (prefix_ind_iff (a 0) (pathTail a)).mp (prefix_tail a ▸ hi)
      have hn : ¬ pathTail a 0 := he.2 h 0 rfl
      have hparts := path_count_split a
      have hp := path_count_split (pathTail a)
      rw [hq, show indicator (a 0) = 1 by simp [indicator, h]] at hparts
      rw [show indicator (pathTail a 0) = 0 by simp [indicator, hn], Nat.zero_add] at hp
      refine ⟨pathTail (pathTail a), ⟨pathTail_independent hI, by omega⟩, ?_⟩
      calc
        pathPrefix True (pathPrefix False (pathTail (pathTail a))) =
          pathPrefix (a 0) (pathPrefix (pathTail a 0) (pathTail (pathTail a))) := by
            rw [show a 0 = True from propext (iff_true_intro h),
              show pathTail a 0 = False from propext (iff_false_intro hn)]
        _ = a := by rw [prefix_tail, prefix_tail]
    · rintro ⟨a, ⟨hi, hr⟩, rfl⟩
      have h' := (prefix_ind_iff False a).mpr ⟨hi, fun h => h.elim⟩
      refine ⟨⟨(prefix_ind_iff True (pathPrefix False a)).mpr ⟨h', ?_⟩, ?_⟩, ?_⟩
      · intro _ j hj
        have he : j = 0 := Fin.ext hj
        rw [he, pathPrefix_head]
        exact id
      · rw [pathPrefix_count, pathPrefix_count, hr]
        simp [indicator, Nat.add_comm]
      · simp [pathPrefix_head]

theorem pathCard_recurrence (n q : Nat) :
    pathCard (n+2) q = pathCard (n+1) q + if q = 0 then 0 else pathCard n (q-1) := by
  change count (propWords (n+2)).items (fun A =>
      PathIndependent A ∧ count (indices (n+2)) A = q) = _
  rw [pathSplitCount _ _ (fun A => A 0), pathCard_head_off]
  cases q with
  | zero =>
    have hZ : count (propWords (n+2)).items (fun A =>
      (PathIndependent A ∧ count (indices (n+2)) A = 0) ∧ A 0) = 0 := by
      apply count_zero
      intro a _ ha
      have he := path_count_split a
      rw [ha.1.2, show indicator (a 0) = 1 by simp [indicator, ha.2]] at he
      omega
    rw [hZ]
    simp
  | succ q =>
    rw [pathCard_head_on]
    simp

private theorem pathCard_zero (q : Nat) :
    pathCard 0 q = if q = 0 then 1 else 0 := by
  have hu (A B : Fin 0 → Prop) : A = B := funext (fun i => Fin.elim0 i)
  let A : Fin 0 → Prop := fun i => Fin.elim0 i
  have hL : (propWords 0).items.Perm [A] := by
    apply perm_of_mem_iff (propWords 0).nodup (by simp)
    intro a
    simpa [Listing.full] using hu a A
  unfold pathCard count
  rw [total_perm hL]
  have hi : PathIndependent A := fun k => Fin.elim0 k
  simp [hi, total, count, indices, indicator, eq_comm]

private theorem pathCard_one (q : Nat) : pathCard 1 q = if q ≤ 1 then 1 else 0 := by
  let L : List (Fin 1 → Prop) := [fun _ => False, fun _ => True]
  have hL : L.Nodup := by
    simp [L]
    intro h
    have h' := congrFun h (0 : Fin 1)
    simp at h'
  have he : (propWords 1).items.Perm L := by
    apply perm_of_mem_iff (propWords 1).nodup hL
    intro a
    rw [show a ∈ (propWords 1).items ↔ True from iff_true_intro ((propWords 1).full a)]
    simp only [L, List.mem_cons, List.not_mem_nil, or_false, true_iff]
    by_cases h : a 0
    · apply Or.inr
      funext j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      rw [hj]
      exact propext (iff_true_intro h)
    · apply Or.inl
      funext j
      have hj : j = 0 := Fin.ext (by have := j.isLt; omega)
      rw [hj]
      exact propext (iff_false_intro h)
  have hi (a : Fin 1 → Prop) : PathIndependent a := by
    intro u v _ _ _
    have hu := u.isLt
    have hv := v.isLt
    exact Fin.ext (by omega)
  unfold pathCard count
  rw [total_perm he]
  cases q with
  | zero => simp [L, total, hi, count, indices, indicator]
  | succ q => cases q <;> simp [L, total, hi, count, indices, indicator]

/-- Number of independent sets of a path equals its formal coefficient. -/
theorem pathCard_eq_path (n q : Nat) : (pathCard n q : Int) = path (n+1) q := by
  have hpair (n : Nat) : (∀ q, (pathCard n q : Int) = path (n+1) q) ∧
      (∀ q, (pathCard (n+1) q : Int) = path (n+2) q) := by
    induction n with
    | zero =>
      constructor
      · intro q
        cases q <;> simp [pathCard_zero, path, one]
      · intro q
        cases q with
        | zero => simp [pathCard_one, path, one, plus, shift]
        | succ q => cases q <;> simp [pathCard_one, path, one, plus, shift]
    | succ n ih =>
      refine ⟨ih.2, fun q => ?_⟩
      rw [pathCard_recurrence n]
      cases q with
      | zero => simp [ih.2, path, plus, shift]
      | succ q =>
        simp only [Nat.succ_ne_zero, if_false, Nat.succ_sub_one, Int.natCast_add, ih.1, ih.2]
        rfl
  exact (hpair n).1 q

/-- Independence polynomial of a disjoint list of arbitrary path lengths. -/
def forestPoly : {m : Nat} → (Fin m → Nat) → Poly
  | 0, _ => one
  | m + 1, w => conv (path (w 0 + 1)) (forestPoly (fun i : Fin m => w i.succ))

theorem forestCard_eq_forestPoly (w : Fin m → Nat) (q : Nat) :
    (forestCard w q : Int) = forestPoly w q := by
  induction m generalizing q with
  | zero =>
    rw [forestCard_zero]
    cases q <;> simp [forestPoly, one]
  | succ m ih =>
    rw [forestCard_conv]
    have ha : (fun k => (pathCard (w 0) k : Int)) = path (w 0 + 1) :=
      funext (pathCard_eq_path _)
    have hb : (fun k => (forestCard (fun i : Fin m => w i.succ) k : Int)) =
        forestPoly (fun i : Fin m => w i.succ) := funext (fun k => ih _ k)
    rw [ha, hb]
    rfl

/-- Reindex the list of arms by an actual finite bijection. This changes neither
the graph-theoretic independence predicate on the arm choices nor their rank. -/
theorem forestCard_reindex (w : Fin m → Nat) (e : Bijection (Fin m)) (q : Nat) :
    forestCard (fun i => w (e.f i)) q = forestCard w q := by
  let L (w : Fin m → Nat) := dependentFunctions (fun i => propWords (w i))
  let T (w : Fin m → Nat) := (i : Fin m) → Fin (w i) → Prop
  let F (A : T w) : T (fun i => w (e.f i)) := fun i => A (e.f i)
  let W := fun i => w (e.f i)
  have he : ((indices m).map e.f).Perm (indices m) := by
    apply perm_of_mem_iff
      (nodup_map_on _ (nodup_indices _) (fun _ _ _ _ h => e.finj h)) (nodup_indices _)
    intro i
    exact ⟨fun _ => mem_indices i, fun _ => List.mem_map.mpr ⟨e.inv i, mem_indices _, e.right i⟩⟩
  have hr (A : T w) : tableRank (F A) = tableRank A := by
    unfold F tableRank
    rw [← total_map (indices m) e.f (fun i => count (indices (w i)) (A i)), total_perm he]
  have hi (A : T w) : tableValid (F A) ↔ tableValid A := by
    constructor
    · intro h i
      have hh := h (e.inv i)
      change PathIndependent (A (e.f (e.inv i))) at hh
      exact Eq.mp (congrArg (fun j => PathIndependent (A j)) (e.right i)) hh
    · intro h i
      exact h (e.f i)
  change count (L W).items (fun A => tableValid A ∧ tableRank A = q) =
      count (L w).items (fun A => tableValid A ∧ tableRank A = q)
  symm
  apply count_bij_filter _ _ _ _ F
  · intro a b h
    funext j
    have hh := congrFun h (e.inv j)
    change a (e.f (e.inv j)) = b (e.f (e.inv j)) at hh
    exact Eq.mp (congrArg (fun i => a i = b i) (e.right j)) hh
  · intro B
    constructor
    · intro hb
      let A : T w := fun i k =>
        ∃ j, ∃ h : e.f j = i, B j ⟨k.val, by simp [W, h, k.isLt]⟩
      have hf : F A = B := by
        funext i k
        apply propext
        constructor
        · rintro ⟨j, h, hB⟩
          have hj : j = i := e.finj h
          subst j
          exact hB
        · intro hB
          exact ⟨i, rfl, hB⟩
      rw [← hf, hi, hr] at hb
      exact ⟨A, hb, hf⟩
    · rintro ⟨a, ha, rfl⟩
      simpa only [hi, hr] using ha

theorem forestPoly_reindex (w : Fin m → Nat) (e : Bijection (Fin m)) :
    forestPoly (fun i => w (e.f i)) = forestPoly w := by
  funext q
  rw [← forestCard_eq_forestPoly, ← forestCard_eq_forestPoly, forestCard_reindex]

private def scale (c : Int) (a : Poly) (k : Nat) : Int := c * a k

private theorem scale_sum (c : Int) (f : Poly) (n : Nat) :
    sum (fun i => c * f i) n = c * sum f n := by
  induction n with
  | zero => simp [sum]
  | succ n ih => simp only [sum, ih, Int.mul_add]

private theorem conv_scale (c : Int) (a b : Poly) (k : Nat) :
    conv (scale c a) b k = c * conv a b k := by
  unfold conv scale
  simp only [Int.mul_assoc]
  exact scale_sum _ _ _

private theorem conv_first_succ (a b : Poly) (k : Nat) :
    conv a b (k+1) = a 0 * b (k+1) + conv (fun i => a (i+1)) b k := by
  unfold conv
  rw [LeafPolynomial.sum_front]
  simp only [Nat.sub_zero]
  congr 1
  apply LeafPolynomial.sum_congr
  intro i hi
  rw [show (k+1)-(i+1) = k-i by omega]

private theorem conv_first (a b : Poly) :
    conv a b = plus (scale (a 0) b) (shift (conv (fun i => a (i+1)) b)) := by
  funext k
  cases k with
  | zero => simp [conv, plus, scale, shift, sum]
  | succ k => simp [plus, scale, shift, conv_first_succ]

theorem conv_assoc (a b c : Poly) (k : Nat) :
    conv (conv a b) c k = conv a (conv b c) k := by
  induction k generalizing a with
  | zero => simp [conv, sum, Int.mul_assoc]
  | succ k ih =>
    rw [conv_first a b, LeafPolynomial.conv_plus_left, conv_scale, LeafPolynomial.conv_shift_left,
      conv_first_succ a (conv b c) k]
    simp only [shift, ih]

theorem forestPoly_mono {w v : Fin m → Nat} (h : ∀ i, w i ≤ v i) (k : Nat) :
    forestPoly w k ≤ forestPoly v k := by
  have hn : ∀ (m : Nat) (w : Fin m → Nat) (k : Nat), 0 ≤ forestPoly w k := by
    intro m w k
    rw [← forestCard_eq_forestPoly]
    omega
  have hp (a b k : Nat) (h : a ≤ b) : path a k ≤ path b k := by
    induction b with
    | zero =>
      have ha : a = 0 := by omega
      subst a
      exact Int.le_refl _
    | succ b ih =>
      by_cases he : a = b+1
      · rw [he]; exact Int.le_refl _
      · exact Int.le_trans (ih (by omega)) (LeafPolynomial.path_mono_one _ _)
  induction m generalizing k with
  | zero => simp [forestPoly]
  | succ m ih =>
    unfold forestPoly
    apply LeafPolynomial.conv_mono_pointwise
    · exact LeafPolynomial.path_nonneg _
    · exact hn m _
    · exact fun i => hp _ _ i (by have := h 0; omega)
    · exact fun i => ih (fun j => h j.succ) i

theorem forestPoly_two (w : Fin (m+2) → Nat) (k : Nat) :
    forestPoly w k =
      conv (conv (path (w 0 + 1)) (path (w (Fin.succ 0) + 1)))
        (forestPoly (fun i : Fin m => w i.succ.succ)) k := by
  change conv (path (w 0 + 1)) (conv (path (w (Fin.succ 0) + 1))
    (forestPoly (fun i : Fin m => w i.succ.succ))) k = _
  rw [conv_assoc]

theorem bring_two (u v : Fin (m+2)) (h : u ≠ v) :
    ∃ e : Bijection (Fin (m+2)), e.f 0 = u ∧ e.f (Fin.succ 0) = v := by
  let e := Bijection.swap 0 u
  let w := e.inv v
  have h0 : w ≠ 0 := by
    intro he
    have hh := e.right v
    change e.f w = v at hh
    rw [he, show e.f 0 = u from Bijection.swap_first ..] at hh
    exact h hh
  have h1 : (Fin.succ (0 : Fin (m+1))) ≠ (0 : Fin (m+2)) := by
    intro h
    have hh := congrArg Fin.val h
    simp at hh
  let f := Bijection.swap (Fin.succ 0) w
  refine ⟨e.compose f, ?_, ?_⟩
  · have hf : f.f 0 = 0 := by
      simp [f, Bijection.swap, Ne.symm h0, Ne.symm h1]
    simp [Bijection.compose, hf, e]
  · change e.f (f.f (Fin.succ 0)) = v
    rw [show f.f (Fin.succ 0) = w from Bijection.swap_first ..]
    exact e.right v

open LeafPolynomial (centreDiff determinant minus)

def pairOff (a b : Nat) (takeShort : Bool) : Poly :=
  if takeShort then conv (path a) (path (b+1)) else conv (path (a+1)) (path b)

def pairOn (a b : Nat) (takeShort : Bool) : Poly :=
  if takeShort then
    if a = 0 then fun _ => 0 else conv (path (a-1)) (path b)
  else
    if b = 0 then fun _ => 0 else conv (path a) (path (b-1))

private theorem shift_pairOn_diff {a b : Nat} (h : a < b) (k : Nat) :
    shift (minus (pairOn a b true) (pairOn a b false)) k = centreDiff a b k := by
  cases b with
  | zero => omega
  | succ b =>
    cases a with
    | zero =>
      cases k with
      | zero => rfl
      | succ k =>
        simp [shift, pairOn, centreDiff, minus,
          show path 0 = one by rfl, LeafPolynomial.conv_one]
    | succ a =>
      cases k with
      | zero => rfl
      | succ k =>
        simp [shift, pairOn, centreDiff, determinant, minus]

/-- Difference of the two fixed residual path products, including the
one-vertex-arm case where selecting the shorter leaf forbids the centre. -/
theorem realPairCombined_sign {a b : Nat} (hab : a < b) {off on : Poly}
    (hdom : ∀ i, on i ≤ off i) (k : Nat) :
    let wt (takeShort : Bool) := conv (pairOff a b takeShort) off k +
      conv (shift (pairOn a b takeShort)) on k
    (a % 2 = 0 → wt false ≤ wt true) ∧ (a % 2 = 1 → wt true ≤ wt false) := by
  dsimp only
  have hoff : conv (pairOff a b true) off k - conv (pairOff a b false) off k =
      conv (determinant a b) off k := by simp [pairOff, determinant, LeafPolynomial.conv_minus_left]
  have hs : minus (shift (pairOn a b true)) (shift (pairOn a b false)) = centreDiff a b := by
    funext j
    rw [← shift_pairOn_diff hab]
    cases j <;> simp [shift, minus]
  have hon : conv (shift (pairOn a b true)) on k - conv (shift (pairOn a b false)) on k =
      conv (centreDiff a b) on k := by rw [← hs, LeafPolynomial.conv_minus_left]
  obtain ⟨hl, hh⟩ := LeafPolynomial.combined_sign hab hdom k
  constructor
  · intro hm
    have := hl hm
    omega
  · intro hm
    have := hh hm
    omega

private theorem pairOff_equal (a : Nat) : pairOff a a false = pairOff a a true := by
  funext k
  exact LeafPolynomial.conv_comm _ _ _

private theorem pairOn_equal (a : Nat) : pairOn a a false = pairOn a a true := by
  funext k
  unfold pairOn
  simp only [if_false, if_true]
  by_cases ha : a = 0
  · simp [ha]
  · simpa [ha] using LeafPolynomial.conv_comm (path a) (path (a-1)) k

def leafOptions (takeShort : Bool) (R : Fin m → Option Bool) :
    Fin (m+2) → Option Bool := Fin.cases (some takeShort) (Fin.cases (some (!takeShort)) R)

@[simp] private theorem leafOptions_zero (takeShort : Bool) (R : Fin m → Option Bool) :
    leafOptions takeShort R 0 = some takeShort := by simp [leafOptions]

@[simp] private theorem leafOptions_one (takeShort : Bool) (R : Fin m → Option Bool) :
    leafOptions takeShort R (Fin.succ 0) = some (!takeShort) := by
  unfold leafOptions
  rw [Fin.cases_succ, Fin.cases_zero]

@[simp] private theorem leafOptions_rest (takeShort : Bool) (R : Fin m → Option Bool)
    (i : Fin m) : leafOptions takeShort R i.succ.succ = R i := by simp [leafOptions]

def restWidth (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool) (on : Bool)
    (i : Fin m) : Nat := width (ell i.succ.succ) on none (R i)

noncomputable def offRest (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool) : Poly :=
  forestPoly (restWidth ell R false)

noncomputable def onRest (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool) : Poly := by
  classical
  exact if ∀ i, Compatible (ell i.succ.succ) true none (R i)
    then forestPoly (restWidth ell R true) else fun _ => 0

theorem onRest_le_offRest (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool) (k : Nat) :
    onRest ell R k ≤ offRest ell R k := by
  classical
  unfold onRest offRest
  by_cases h : ∀ i, Compatible (ell i.succ.succ) true none (R i)
  · rw [if_pos h]
    apply forestPoly_mono
    intro i
    unfold restWidth
    rw [width_on]
    omega
  · rw [if_neg h, ← forestCard_eq_forestPoly]
    omega

private theorem cutWeight_off (a : Nat) (take : Bool) :
    path (width (a+1) false none (some take) + 1) =
      if take then path a else path (a+1) := by
  cases take
  · simp [width, lo, hi, cut, first]
  · cases a with
    | zero => rfl
    | succ a => simp [width, lo, hi, cut, first, Nat.add_sub_cancel]

private theorem cutWeight_on (a : Nat) (take : Bool) (h : take = true → 0 < a) :
    path (width (a+1) true none (some take) + 1) =
      if take then path (a-1) else path a := by
  cases take
  · cases a with
    | zero => rfl
    | succ a => simp [width, lo, hi, cut, first]
  · have ha := h rfl
    cases a with
    | zero => omega
    | succ a =>
      cases a with
      | zero => rfl
      | succ a => simp [width, lo, hi, cut, first]

private theorem stateOff (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool)
    (hl : ∀ i, 0 < ell i) {a b : Nat} (ha : ell 0 = a+1) (hb : ell (Fin.succ 0) = b+1)
    (takeShort : Bool) (k : Nat) :
    let right := leafOptions takeShort R
    let r := k + chosenCount (fun _ => none) right
    (fixedFibreCount ell false (fun _ => none) right r : Int) =
      conv (pairOff a b takeShort) (offRest ell R) k := by
  dsimp only
  rw [fixedFibreCount_exact hl (by simp)]
  rw [if_pos ⟨fun i => compatible_off (by simp), by simp [first]⟩]
  simp only [first, Nat.zero_add, Nat.add_sub_cancel]
  rw [independentPathForestCount_eq_forestCard, forestCard_eq_forestPoly, forestPoly_two]
  simp only [leafOptions_zero, leafOptions_one, leafOptions_rest, ha, hb, cutWeight_off, offRest]
  cases takeShort <;> rfl

private theorem selected_compatible {a : Nat} {take : Bool} :
    Compatible (a+1) true none (some take) ↔ (take = true → 0 < a) := by
  cases take <;> simp [Compatible, first]
  omega

private theorem allCompatible_iff (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool)
    {a b : Nat} (ha : ell 0 = a+1) (hb : ell (Fin.succ 0) = b+1)
    (take : Bool) :
    (∀ i, Compatible (ell i) true none (leafOptions take R i)) ↔
      (take = true → 0 < a) ∧ ((!take) = true → 0 < b) ∧
        ∀ i, Compatible (ell i.succ.succ) true none (R i) := by
  constructor
  · intro h
    exact ⟨selected_compatible.mp (by simpa [ha] using h 0),
      selected_compatible.mp (by simpa only [hb, leafOptions_one] using h (Fin.succ 0)), fun j => by simpa using h j.succ.succ⟩
  · intro h i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ha] using selected_compatible.mpr h.1
    · refine Fin.cases ?_ (fun k => ?_) j
      · simpa only [hb, leafOptions_one] using selected_compatible.mpr h.2.1
      · simpa using h.2.2 k

private theorem conv_zero_left (b : Poly) (k : Nat) :
    conv (fun _ => 0) b k = 0 := by
  unfold conv
  simp only [Int.zero_mul]
  induction k with
  | zero => rfl
  | succ k ih => simpa [sum] using ih

private theorem conv_zero_right (b : Poly) (k : Nat) :
    conv b (fun _ => 0) k = 0 := by rw [LeafPolynomial.conv_comm]; exact conv_zero_left b k

private theorem stateOn (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool)
    (hl : ∀ i, 0 < ell i) {a b : Nat} (ha : ell 0 = a+1) (hb : ell (Fin.succ 0) = b+1)
    (takeShort : Bool) (k : Nat) :
    let right := leafOptions takeShort R
    let r := k + chosenCount (fun _ => none) right
    (fixedFibreCount ell true (fun _ => none) right r : Int) =
      conv (shift (pairOn a b takeShort)) (onRest ell R) k := by
  classical
  dsimp only
  rw [fixedFibreCount_exact hl (by simp), LeafPolynomial.conv_shift_left]
  cases k with
  | zero =>
    rw [if_neg]
    · rfl
    · intro h
      have hh := h.2
      simp [first] at hh
      omega
  | succ k =>
    have hk : first true + chosenCount (fun (_ : Fin (m+2)) => none) (leafOptions takeShort R) ≤
        k + 1 + chosenCount (fun (_ : Fin (m+2)) => none) (leafOptions takeShort R) := by
      simp [first, Nat.add_comm, Nat.add_left_comm]
    have hsub : k + 1 + chosenCount (fun (_ : Fin (m+2)) => none) (leafOptions takeShort R) -
      (first true + chosenCount (fun (_ : Fin (m+2)) => none) (leafOptions takeShort R)) = k := by
      simp [first]
      omega
    by_cases hC : ∀ i, Compatible (ell i) true none (leafOptions takeShort R i)
    · have h := (allCompatible_iff ell R ha hb takeShort).mp hC
      rw [if_pos ⟨hC, hk⟩, hsub, independentPathForestCount_eq_forestCard,
        forestCard_eq_forestPoly, forestPoly_two]
      simp only [shift, leafOptions_zero, leafOptions_one, leafOptions_rest, ha, hb,
        cutWeight_on a takeShort h.1, cutWeight_on b (!takeShort) h.2.1, onRest, if_pos h.2.2]
      cases he : takeShort
      · have hb0 : b ≠ 0 := by have hp := h.2.1 (by simp [he]); omega
        simp [pairOn, he, hb0]
        rfl
      · have ha0 : a ≠ 0 := by have hp := h.1 he; omega
        simp [pairOn, he, ha0]
        rfl
    · rw [if_neg (fun h => hC h.1)]
      change (0 : Int) = conv (pairOn a b takeShort) (onRest ell R) k
      by_cases hrest : ∀ i, Compatible (ell i.succ.succ) true none (R i)
      · have hbad : ¬ ((takeShort = true → 0 < a) ∧ ((!takeShort) = true → 0 < b)) :=
          fun h => hC ((allCompatible_iff ell R ha hb takeShort).mpr ⟨h.1, h.2, hrest⟩)
        cases ht : takeShort
        · have hb0 : b = 0 := by
            simp [ht] at hbad
            omega
          simp [pairOn, hb0, conv_zero_left]
        · have ha0 : a = 0 := by
            simp [ht] at hbad
            omega
          simp [pairOn, ha0, conv_zero_left]
      · simp [onRest, hrest, conv_zero_right]

private theorem chosenCount_leafOptions (R : Fin m → Option Bool) (take : Bool) :
    chosenCount (fun _ => none) (leafOptions take R) =
      1 + chosenCount (fun _ => none) R := by
  have hstep {n : Nat} (f : Fin (n+1) → Nat) :
      total (indices (n+1)) f = f 0 + total (indices n) (fun i => f i.succ) := by
    change f 0 + total ((indices n).map Fin.succ) f = _
    rw [total_map]
  unfold chosenCount
  rw [hstep, hstep]
  have h : (fun i : Fin m => indicator ((none : Option Bool) = some true) +
    indicator (leafOptions take R i.succ.succ = some true)) =
      (fun i : Fin m => indicator ((none : Option Bool) = some true) + indicator (R i = some true)) := by
    funext i; simp
  rw [h]
  simp only [leafOptions_zero, leafOptions_one]
  cases take <;> simp [indicator, Nat.add_assoc]

/-- Whole graph completion weights, with left labels erased and selected leaf
swapped between first and second arms, have the determinant comparison sign. -/
noncomputable def headPairWeight (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool)
    (take : Bool) (k : Nat) : Nat :=
  let right := leafOptions take R
  let r := k + 1 + chosenCount (fun _ => none) R
  fixedFibreCount ell false (fun _ => none) right r +
    fixedFibreCount ell true (fun _ => none) right r

theorem headPairWeight_sign (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool)
    (hl : ∀ i, 0 < ell i) {a b : Nat} (ha : ell 0 = a+1) (hb : ell (Fin.succ 0) = b+1)
    (hab : a < b) (k : Nat) :
    (a % 2 = 0 → headPairWeight ell R false k ≤ headPairWeight ell R true k) ∧
    (a % 2 = 1 → headPairWeight ell R true k ≤ headPairWeight ell R false k) := by
  have hw (take : Bool) : (headPairWeight ell R take k : Int) =
      conv (pairOff a b take) (offRest ell R) k +
      conv (shift (pairOn a b take)) (onRest ell R) k := by
    unfold headPairWeight
    rw [Int.natCast_add, ← stateOff ell R hl ha hb take k, ← stateOn ell R hl ha hb take k]
    simp [chosenCount_leafOptions, Nat.add_assoc]
  have hc := realPairCombined_sign hab (onRest_le_offRest ell R) k
  constructor
  · intro h
    have := (hc.1 h)
    dsimp only at this
    rw [← hw false, ← hw true] at this
    omega
  · intro h
    have := (hc.2 h)
    dsimp only at this
    rw [← hw false, ← hw true] at this
    omega

theorem headPairWeight_equal (ell : Fin (m+2) → Nat) (R : Fin m → Option Bool)
    (hl : ∀ i, 0 < ell i) {a : Nat} (ha : ell 0 = a+1) (hb : ell (Fin.succ 0) = a+1)
    (k : Nat) :
    headPairWeight ell R false k = headPairWeight ell R true k := by
  have hw (take : Bool) : (headPairWeight ell R take k : Int) =
      conv (pairOff a a take) (offRest ell R) k +
      conv (shift (pairOn a a take)) (onRest ell R) k := by
    unfold headPairWeight
    rw [Int.natCast_add, ← stateOff ell R hl ha hb take k, ← stateOn ell R hl ha hb take k]
    simp [chosenCount_leafOptions, Nat.add_assoc]
  have he : (headPairWeight ell R false k : Int) = headPairWeight ell R true k := by
    rw [hw false, hw true, pairOff_equal, pairOn_equal]
  omega

private theorem indices_perm_map (e : Bijection (Fin m)) :
    ((indices m).map e.f).Perm (indices m) := by
  apply perm_of_mem_iff
    (nodup_map_on _ (nodup_indices _) (fun _ _ _ _ h => e.finj h)) (nodup_indices _)
  intro i
  exact ⟨fun _ => mem_indices i, fun _ => List.mem_map.mpr ⟨e.inv i, mem_indices _, e.right i⟩⟩

theorem chosenCount_reindex (L R : Fin m → Option Bool) (e : Bijection (Fin m)) :
    chosenCount (fun i => L (e.f i)) (fun i => R (e.f i)) = chosenCount L R := by
  unfold chosenCount
  rw [← total_map (indices m) e.f
    (fun i => indicator (L i = some true) + indicator (R i = some true)),
    total_perm (indices_perm_map e)]

theorem fixedFibreCount_reindex (ell : Fin m → Nat) (L R : Fin m → Option Bool)
    (hl : ∀ i, 0 < ell i) (hL : ∀ i, L i ≠ none → 3 ≤ ell i)
    (e : Bijection (Fin m)) (on : Bool) (r : Nat) :
    fixedFibreCount (fun i => ell (e.f i)) on (fun i => L (e.f i)) (fun i => R (e.f i)) r =
      fixedFibreCount ell on L R r := by
  classical
  rw [fixedFibreCount_exact (fun i => hl (e.f i)) (fun i => hL (e.f i)),
    fixedFibreCount_exact hl hL, chosenCount_reindex,
    independentPathForestCount_eq_forestCard, independentPathForestCount_eq_forestCard]
  rw [forestCard_reindex (fun i => width (ell i) on (L i) (R i)) e]
  have hC : (∀ i, Compatible (ell (e.f i)) on (L (e.f i)) (R (e.f i))) ↔
      (∀ i, Compatible (ell i) on (L i) (R i)) := by
    constructor
    · intro h i
      simpa only [e.right] using h (e.inv i)
    · intro h i
      exact h (e.f i)
  by_cases h : ∀ i, Compatible (ell i) on (L i) (R i)
  · simp [h, hC.mpr h]
  · have hh : ¬ ∀ i, Compatible (ell (e.f i)) on (L (e.f i)) (R (e.f i)) := fun q => h (hC.mp q)
    simp [h, hh]

noncomputable def actualLeafWeight (ell : Fin m → Nat) (right : Fin m → Option Bool) (r : Nat) : Nat :=
  fixedFibreCount ell false (fun _ => none) right r +
    fixedFibreCount ell true (fun _ => none) right r

theorem actualLeafWeight_reindex (ell : Fin m → Nat) (R : Fin m → Option Bool)
    (hl : ∀ i, 0 < ell i) (e : Bijection (Fin m)) (r : Nat) :
    actualLeafWeight (fun i => ell (e.f i)) (fun i => R (e.f i)) r =
      actualLeafWeight ell R r := by
  unfold actualLeafWeight
  rw [fixedFibreCount_reindex ell (fun _ => none) R hl (by simp) e false r,
    fixedFibreCount_reindex ell (fun _ => none) R hl (by simp) e true r]

private theorem eq_leafOptions (S : Fin (m+2) → Option Bool)
    (take : Bool) (ha : S 0 = some take) (hb : S (Fin.succ 0) = some (!take)) :
    S = leafOptions take (fun i => S i.succ.succ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [leafOptions_zero]; exact ha
  · refine Fin.cases ?_ (fun k => ?_) j
    · rw [leafOptions_one]; exact hb
    · rw [leafOptions_rest]

private theorem actualLeafWeight_zero (ell : Fin m → Nat) (R : Fin m → Option Bool)
    (hl : ∀ i, 0 < ell i) {r : Nat} (hr : r < chosenCount (fun _ => none) R) :
    actualLeafWeight ell R r = 0 := by
  unfold actualLeafWeight
  rw [fixedFibreCount_exact hl (by simp), fixedFibreCount_exact hl (by simp)]
  have he (on : Bool) : ¬ first on + chosenCount (fun _ => none) R ≤ r := by omega
  rw [if_neg (fun h => he false h.2), if_neg (fun h => he true h.2)]

theorem actualLeafWeight_sign' (ell : Fin (m+2) → Nat) (R S : Fin (m+2) → Option Bool)
    (hl : ∀ i, 0 < ell i) (u v : Fin (m+2)) (huv : u ≠ v)
    (hR : R u = some true ∧ R v = some false) (hS : S u = some false ∧ S v = some true)
    (hrest : ∀ i, i ≠ u → i ≠ v → R i = S i) (r : Nat) :
    (ell u < ell v → ell u % 2 = 1 → actualLeafWeight ell S r ≤ actualLeafWeight ell R r) ∧
    (ell u < ell v → ell u % 2 = 0 → actualLeafWeight ell R r ≤ actualLeafWeight ell S r) ∧
    (ell u = ell v → actualLeafWeight ell R r = actualLeafWeight ell S r) := by
  obtain ⟨e, he0, he1⟩ := bring_two u v huv
  rw [← actualLeafWeight_reindex ell S hl e, ← actualLeafWeight_reindex ell R hl e]
  let w := fun i => ell (e.f i)
  let T (i : Fin m) := R (e.f i.succ.succ)
  have heR : (fun i => R (e.f i)) = leafOptions true T := eq_leafOptions _ true
    (by simpa only [he0] using hR.1) (by change R (e.f (Fin.succ 0)) = some false; rw [he1]; exact hR.2)
  have heS : (fun i => S (e.f i)) = leafOptions false T := by
    rw [eq_leafOptions (fun i => S (e.f i)) false (by simpa only [he0] using hS.1)
      (by change S (e.f (Fin.succ 0)) = some true; rw [he1]; exact hS.2)]
    apply congrArg (leafOptions false)
    funext j
    apply (hrest _ ?_ ?_).symm
    · intro h
      rw [← he0] at h
      have hh := congrArg Fin.val (e.finj h)
      simp only [Fin.val_succ, Fin.val_zero] at hh
      omega
    · intro h
      rw [← he1] at h
      have hh := congrArg Fin.val (e.finj h)
      simp only [Fin.val_succ, Fin.val_zero] at hh
      omega
  rw [heR, heS]
  let t := chosenCount (fun _ => none) T
  by_cases hr : t+1 ≤ r
  · let k := r - (t+1)
    have hq : r = k+1+t := by dsimp [k]; omega
    rw [hq]
    change (ell u < ell v → ell u % 2 = 1 → headPairWeight w T false k ≤ headPairWeight w T true k) ∧
      (ell u < ell v → ell u % 2 = 0 → headPairWeight w T true k ≤ headPairWeight w T false k) ∧
      (ell u = ell v → headPairWeight w T true k = headPairWeight w T false k)
    let a := ell u - 1
    let b := ell v - 1
    have hu := hl u
    have hv := hl v
    have ha : w 0 = a+1 := by dsimp [w,a]; rw [he0]; omega
    have hb : w (Fin.succ 0) = b+1 := by
      change ell (e.f (Fin.succ 0)) = ell v - 1 + 1
      rw [he1]
      omega
    have hw (i) : 0 < w i := hl _
    refine ⟨?_, ?_, ?_⟩
    · intro h hp
      exact (headPairWeight_sign w T hw ha hb (by dsimp [a,b]; omega) k).1 (by dsimp [a]; omega)
    · intro h hp
      exact (headPairWeight_sign w T hw ha hb (by dsimp [a,b]; omega) k).2 (by dsimp [a]; omega)
    · intro h
      have h' : a = b := by dsimp [a,b]; omega
      rw [← h'] at hb
      exact (headPairWeight_equal w T hw ha hb k).symm
  · have hT (take : Bool) : r < chosenCount (fun _ => none) (leafOptions take T) := by
      rw [chosenCount_leafOptions]
      change r < 1+t
      omega
    rw [actualLeafWeight_zero w _ (fun i => hl (e.f i)) (hT true),
      actualLeafWeight_zero w _ (fun i => hl (e.f i)) (hT false)]
    simp

theorem actualLeafWeight_preferred {ell : Fin m → Nat} (R S : Fin m → Option Bool)
    (hl : ∀ i, 0 < ell i) (u v : Fin m) (huv : u ≠ v) (hp : PreferredArm ell v)
    (hR : R u = some true ∧ R v = some false) (hS : S u = some false ∧ S v = some true)
    (hrest : ∀ i, i ≠ u → i ≠ v → R i = S i) (r : Nat) :
    actualLeafWeight ell R r ≤ actualLeafWeight ell S r := by
  cases m with
  | zero => exact Fin.elim0 u
  | succ m =>
    cases m with
    | zero =>
      have he : u = v := Fin.ext (by have hu := u.isLt; have hv := v.isLt; omega)
      exact (huv he).elim
    | succ m =>
      have h := actualLeafWeight_sign' ell R S hl u v huv hR hS hrest r
      by_cases he : ell u = ell v
      · exact Nat.le_of_eq (h.2.2 he)
      · rcases hp with ⟨hv, hmin⟩ | ⟨hall, hmax⟩
        · by_cases hle : ell u < ell v
          · have hu : ell u % 2 = 0 := by
              by_cases hh : ell u % 2 = 1
              · have := hmin u hh
                omega
              · omega
            exact h.2.1 hle hu
          · have hr' : ell v < ell u := by omega
            have hh := actualLeafWeight_sign' ell S R hl v u (Ne.symm huv)
              ⟨hS.2, hS.1⟩ ⟨hR.2, hR.1⟩ (fun i hi hj => (hrest i hj hi).symm) r
            exact hh.1 hr' hv
        · have hle : ell u < ell v := by have := hmax u; omega
          exact h.2.1 hle (hall u)

#print axioms forestCard_eq_forestPoly
#print axioms actualLeafWeight_preferred

#print axioms headPairWeight_sign
#print axioms headPairWeight_equal



#print axioms forestCard_reindex

end General.GraphLeafWeights


