module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Finite

@[expose] public section

namespace PairSeat

noncomputable def indicator (p : Prop) : Nat := by
  classical exact if p then 1 else 0

noncomputable def select (xs : List α) (p : α → Prop) : List α := by
  classical exact xs.filter (fun x => decide (p x))

@[simp] theorem mem_select {xs : List α} {p : α → Prop} {x : α} :
    x ∈ select xs p ↔ x ∈ xs ∧ p x := by
  classical simp [select]

theorem nodup_select {xs : List α} (hd : xs.Nodup) (p : α → Prop) : (select xs p).Nodup := by
  classical exact List.filter_sublist.nodup hd

theorem select_cons (a : α) (xs : List α) (p : α → Prop) :
    select (a :: xs) p = @ite _ (p a) (Classical.propDecidable _) (a :: select xs p) (select xs p) := by
  classical
  by_cases h : p a <;> simp [select, h]

noncomputable def count (xs : List α) (p : α → Prop) : Nat := total xs (fun x => indicator (p x))

theorem count_length (xs : List α) (p : α → Prop) : count xs p = (select xs p).length := by
  classical
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [select_cons]
    change indicator (p a) + count xs p = _
    rw [ih]
    by_cases h : p a <;> simp [indicator, h] <;> omega

theorem indicator_congr {p q : Prop} (h : p ↔ q) : indicator p = indicator q := by
  rw [propext h]

theorem count_congr {xs : List α} {p q : α → Prop} (h : ∀ x ∈ xs, p x ↔ q x) :
    count xs p = count xs q := total_congr_on fun x hx => indicator_congr (h x hx)

theorem count_once {xs : List α} (hd : xs.Nodup) (hx : x ∈ xs) :
    count xs (fun y => y = x) = 1 := by
  rw [count_length]
  have h := perm_of_mem_iff (nodup_select hd _) (by simp : [x].Nodup) (by
    intro y
    rw [mem_select]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨And.right, fun e => ⟨e.symm ▸ hx, e⟩⟩)
  exact h.length_eq

theorem count_zero {xs : List α} {p : α → Prop} (h : ∀ x ∈ xs, ¬ p x) : count xs p = 0 := by
  have he : count xs p = total xs (fun _ => 0) :=
    total_congr_on fun x hx => by classical simp [indicator, h x hx]
  rw [he, total_const, Nat.mul_zero]

theorem total_scale (xs : List α) (f : α → Nat) (k : Nat) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_mul]

theorem total_select (xs : List α) (p : α → Prop) (f : α → Nat) :
    total (select xs p) f = total xs (fun x => indicator (p x) * f x) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [select_cons]
    change total _ f = indicator (p x) * f x + total xs (fun x => indicator (p x) * f x)
    rw [← ih]
    by_cases h : p x <;> simp [indicator, h]

theorem count_split_fibres {O : List β} (hn : O.Nodup) {G : List α}
    (f : α → β) (hO : ∀ a ∈ G, f a ∈ O) (p : β → Prop) :
    count G (fun a => p (f a)) = total (select O p) (fun b => count G (fun a => f a = b)) := by
  rw [total_select]
  have hh : total O (fun b => indicator (p b) * count G (fun a => f a = b)) =
      total O (fun b => total G (fun a => indicator (p b) * indicator (f a = b))) := by
    apply total_congr_on
    intro b _
    unfold count
    simp only [Nat.mul_comm (indicator (p b)), ← total_scale]
  rw [hh, total_comm]
  apply total_congr_on
  intro a ha
  by_cases hp : p (f a)
  · have he : total O (fun b => indicator (p b) * indicator (f a = b)) =
        count O (fun b => b = f a) := by
      apply total_congr_on
      intro b _
      classical
      by_cases e : b = f a
      · subst b; simp [indicator, hp]
      · simp [indicator, e, Ne.symm e]
    rw [he, count_once hn (hO a ha)]
    classical simp [indicator, hp]
  · have he : total O (fun b => indicator (p b) * indicator (f a = b)) =
        total O (fun _ => 0) := by
      apply total_congr_on
      intro b _
      classical
      by_cases e : b = f a
      · subst b; simp [indicator, hp]
      · simp [indicator, Ne.symm e]
    rw [he, total_const, Nat.mul_zero]
    classical simp [indicator, hp]

/-- Finite double counting with any number of preimages per template, constant across its orbit. -/
theorem sample_bound {G : List γ} {T : List τ} {O : List α} (hO : O.Nodup)
    (hG : 0 < G.length) (sample : γ → τ → α)
    (hb : ∀ g ∈ G, ∀ t ∈ T, sample g t ∈ O)
    (hu : ∀ t ∈ T, ∀ a ∈ O, ∀ b ∈ O,
      count G (fun g => sample g t = a) = count G (fun g => sample g t = b))
    (p : α → Prop) (k : Nat)
    (hl : ∀ g ∈ G, count T (fun t => p (sample g t)) ≤ k) :
    T.length * count O p ≤ k * O.length := by
  classical
  cases O with
  | nil => simp [count]
  | cons a os =>
    let O := a :: os
    let fibre (t : τ) := count G (fun g => sample g t = a)
    have hmain (t : τ) (ht : t ∈ T) (q : α → Prop) :
        count G (fun g => q (sample g t)) = count O q * fibre t := by
      rw [count_split_fibres hO (fun g => sample g t) (fun g hg => hb g hg t ht), count_length O q]
      rw [← total_const (select O q) (fibre t)]
      apply total_congr_on
      intro b hmem
      exact hu t ht b (mem_select.mp hmem).1 a (.head os)
    have hsize (t : τ) (ht : t ∈ T) : G.length = O.length * fibre t := by
      have h := hmain t ht (fun _ => True)
      simp [count, indicator, total_one] at h
      exact h
    have hmass (t : τ) (ht : t ∈ T) :
        count G (fun g => p (sample g t)) * O.length = count O p * G.length := by
      rw [hmain t ht p, hsize t ht]
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have hcollapse := total_congr_on (xs := T) (fun t ht => hmass t ht)
    rw [total_scale, total_const] at hcollapse
    have hcomm : total T (fun t => count G (fun g => p (sample g t))) =
        total G (fun g => count T (fun t => p (sample g t))) :=
      total_comm T G (fun t g => indicator (p (sample g t)))
    rw [hcomm] at hcollapse
    have hle := total_mono (f := fun g => count T (fun t => p (sample g t)))
      (g := fun _ => k) hl
    rw [total_const] at hle
    have hm := Nat.mul_le_mul_right O.length hle
    rw [hcollapse] at hm
    apply Nat.le_of_mul_le_mul_left (c := G.length) _ hG
    change G.length * (T.length * count O p) ≤ G.length * (k * O.length)
    simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hm

end PairSeat
