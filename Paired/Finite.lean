module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Init

@[expose] public section

namespace PairSeat

/-- A duplicate-free enumeration of the individual arms. -/
def indices : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => ⟨0, Nat.zero_lt_succ n⟩ :: (indices n).map Fin.succ

theorem mem_indices (i : Fin n) : i ∈ indices n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [indices]
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨j, ih j, rfl⟩))

@[simp] theorem length_indices (n : Nat) : (indices n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [indices, ih]

theorem nodup_map_on (f : α → β) {xs : List α} (hd : xs.Nodup)
    (hi : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    rw [List.nodup_cons] at hd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hd.2 (fun x hx y hy => hi x (.tail a hx) y (.tail a hy))⟩
    intro hf
    obtain ⟨b, hb, he⟩ := List.mem_map.mp hf
    have hab := hi b (.tail a hb) a (.head xs) he
    exact hd.1 (hab ▸ hb)

theorem nodup_indices (n : Nat) : (indices n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [indices, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨j, _, he⟩ := List.mem_map.mp h
      have hv := congrArg Fin.val he
      change j.val + 1 = 0 at hv
      omega
    · exact nodup_map_on Fin.succ ih (fun a _ b _ h => Fin.ext (by
        have hv := congrArg Fin.val h
        change a.val + 1 = b.val + 1 at hv
        omega))

def total (xs : List α) (weight : α → Nat) : Nat :=
  (xs.map weight).sum

@[simp] theorem total_nil (f : α → Nat) : total [] f = 0 := rfl

@[simp] theorem total_cons (x : α) (xs : List α) (f : α → Nat) :
    total (x :: xs) f = f x + total xs f := rfl

theorem total_map (xs : List α) (f : α → β) (g : β → Nat) :
    total (xs.map f) g = total xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem total_mono {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [total_cons]
    exact Nat.add_le_add (h x (.head xs)) (ih fun y hy => h y (.tail x hy))

theorem total_lt {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) (hstrict : ∃ x ∈ xs, f x < g x) :
    total xs f < total xs g := by
  induction xs with
  | nil => obtain ⟨_, hx, _⟩ := hstrict; cases hx
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, f y ≤ g y := fun y hy => h y (.tail x hy)
    obtain ⟨y, hy, hs⟩ := hstrict
    simp only [total_cons]
    rcases List.mem_cons.mp hy with he | hy
    · subst y
      have := total_mono ht
      omega
    · have htail := ih ht ⟨y, hy, hs⟩
      have hhead := h x (.head xs)
      omega

theorem total_add (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih]; omega

@[simp] theorem total_one (xs : List α) : total xs (fun _ => 1) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total_cons, ih, List.length_cons]; omega

theorem total_replace [DecidableEq α] {xs : List α} {i : α}
    (hn : xs.Nodup) (hi : i ∈ xs) {f g : α → Nat}
    (he : ∀ j, j ≠ i → f j = g j) :
    total xs f + g i = total xs g + f i := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    rcases List.nodup_cons.mp hn with ⟨hx, hxs⟩
    simp only [total_cons]
    by_cases h : x = i
    · subst x
      have e : total xs f = total xs g := Nat.le_antisymm
        (total_mono fun j hj => Nat.le_of_eq (he j (fun h => hx (h ▸ hj))))
        (total_mono fun j hj => Nat.le_of_eq (he j (fun h => hx (h ▸ hj))).symm)
      omega
    · have hh := he x h
      have hmem := (List.mem_cons.mp hi).resolve_left (Ne.symm h)
      have ht := ih hxs hmem
      omega

theorem perm_of_mem_iff {xs ys : List α} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  classical
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact List.Perm.nil
    | cons a ys => cases (h a).mpr (.head ys)
  | cons a xs ih =>
    have hp := List.perm_cons_erase ((h a).mp (.head xs))
    apply (List.Perm.cons a (ih (List.nodup_cons.mp hx).2 (hy.erase a) ?_)).trans hp.symm
    intro b
    rw [hy.mem_erase_iff]
    constructor
    · intro hb
      exact ⟨fun e => (List.nodup_cons.mp hx).1 (e ▸ hb), (h b).mp (.tail a hb)⟩
    · rintro ⟨hne, hb⟩
      exact (List.mem_cons.mp ((h b).mpr hb)).resolve_left hne

theorem length_le_of_subset {xs ys : List α} (hx : xs.Nodup)
    (hs : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have hm := hs a (.head xs)
    have hd := List.nodup_cons.mp hx
    have hl := ih hd.2 (ys := ys.erase a) (fun b hb => by
      have hne : b ≠ a := fun e => hd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hs b (.tail a hb)))
    have hy := (List.perm_cons_erase hm).length_eq
    simp only [List.length_cons] at hy ⊢
    omega

theorem total_perm {xs ys : List α} (h : xs.Perm ys) (f : α → Nat) :
    total xs f = total ys f := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem total_const (xs : List α) (n : Nat) : total xs (fun _ => n) = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul, Nat.add_comm]

theorem total_comm (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total_nil]
    rw [total_const, Nat.mul_zero]
  | cons x xs ih =>
    simp only [total_cons, ih]
    exact (total_add ys (f x) (fun y => total xs (fun a => f a y))).symm

theorem total_congr_on {xs : List α} {f g : α → Nat} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g :=
  Nat.le_antisymm (total_mono fun x hx => Nat.le_of_eq (h x hx))
    (total_mono fun x hx => Nat.le_of_eq (h x hx).symm)

theorem nodup_attach {xs : List α} (h : xs.Nodup) : xs.attach.Nodup := by
  have hm : (xs.attach.map Subtype.val).Nodup := by simpa using h
  exact List.Pairwise.of_map Subtype.val (fun a b he e => he (congrArg Subtype.val e)) hm

theorem exists_least_int (xs : List α) (h : xs ≠ []) (f : α → Int) :
    ∃ a ∈ xs, ∀ b ∈ xs, f a ≤ f b := by
  induction xs with
  | nil => exact False.elim (h rfl)
  | cons a xs ih =>
    by_cases hn : xs = []
    · subst xs
      refine ⟨a, .head _, fun b hb => ?_⟩
      have he : b = a := by simpa using hb
      rw [he]
      exact Int.le_refl _
    · obtain ⟨c, hc, hmin⟩ := ih hn
      by_cases he : f a ≤ f c
      · exact ⟨a, .head _, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · exact Int.le_refl _
          · exact Int.le_trans he (hmin b hb)⟩
      · exact ⟨c, .tail _ hc, fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb
          · omega
          · exact hmin b hb⟩

end PairSeat
