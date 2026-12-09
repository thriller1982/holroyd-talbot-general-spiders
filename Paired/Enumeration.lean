module

/- Paired-seat lemmas adapted from holroyd-talbot-depth3 (MIT), thriller1982.
   These auxiliary labels are not vertices of the depth-four spider. -/
public import Paired.Counting

@[expose] public section

namespace PairSeat

structure Listing (α : Type) where
  items : List α
  nodup : items.Nodup
  full : ∀ a, a ∈ items

def CountingPair (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x,y)))

theorem mem_countingPair {xs : List α} {ys : List β} {a : α} {b : β} :
    (a,b) ∈ CountingPair xs ys ↔ a ∈ xs ∧ b ∈ ys := by
  constructor
  · intro hm
    obtain ⟨x, hx, he⟩ := List.mem_flatMap.mp hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp he
    cases he
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact List.mem_flatMap.mpr ⟨a, hx, List.mem_map.mpr ⟨b, hy, rfl⟩⟩

theorem nodup_countingPair {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup) :
    (CountingPair xs ys).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    have hd := List.nodup_cons.mp hx
    change (ys.map (fun y => (a,y)) ++ CountingPair xs ys).Nodup
    apply List.pairwise_append.mpr
    refine ⟨nodup_map_on _ hy (fun x _ y _ h => congrArg Prod.snd h), ih hd.2, ?_⟩
    intro p hp q hq h
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hp
    subst q
    exact hd.1 (mem_countingPair.mp hq).1

theorem total_append (xs ys : List α) (f : α → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

theorem total_countingPair (xs : List α) (ys : List β) (f : α × β → Nat) :
    total (CountingPair xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change total (ys.map (fun y => (a,y)) ++ CountingPair xs ys) f = _
    simp [total_append, total_map, ih]

@[simp] theorem length_countingPair (xs : List α) (ys : List β) :
    (CountingPair xs ys).length = xs.length * ys.length := by
  rw [← total_one (CountingPair xs ys), total_countingPair]
  simp [total_const]

def Listing.prod (A : Listing α) (B : Listing β) : Listing (α × β) :=
  ⟨CountingPair A.items B.items, nodup_countingPair A.nodup B.nodup,
    fun (a,b) => mem_countingPair.mpr ⟨A.full a, B.full b⟩⟩

def Listing.image (A : Listing α) (f : α → β) (g : β → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ b, f (g b) = b) : Listing β :=
  ⟨A.items.map f, nodup_map_on f A.nodup (fun a _ b _ he => by
      simpa only [hleft] using congrArg g he),
    fun b => List.mem_map.mpr ⟨g b, A.full _, hright b⟩⟩

def Listing.fin (n : Nat) : Listing (Fin n) := ⟨indices n, nodup_indices n, mem_indices⟩

def Listing.bool : Listing Bool where
  items := [false, true]
  nodup := by decide
  full := by intro b; cases b <;> decide

def Listing.functions (A : Listing α) : (n : Nat) → Listing (Fin n → α)
  | 0 => {
      items := [fun x => Fin.elim0 x]
      nodup := by simp
      full := fun f => List.mem_cons.mpr (.inl (funext fun x => Fin.elim0 x)) }
  | n + 1 => (A.prod (A.functions n)).image
      (fun p => Fin.cases p.1 p.2) (fun f => (f 0, fun j => f j.succ))
      (fun (a, f) => by simp)
      (fun f => funext (Fin.cases (by simp) (fun i => by simp)))

noncomputable def Listing.subtype (A : Listing α) (p : α → Prop) : Listing {a // p a} where
  items := (select A.items p).attach.map (fun a => ⟨a.val, (mem_select.mp a.property).2⟩)
  nodup := nodup_map_on _ (nodup_attach (nodup_select A.nodup p)) (fun a _ b _ h =>
    Subtype.ext (congrArg (fun x : {x // p x} => x.val) h))
  full := fun a => by
    let b : {x // x ∈ select A.items p} := ⟨a.val, mem_select.mpr ⟨A.full a.val, a.property⟩⟩
    exact List.mem_map.mpr ⟨b, List.mem_attach _ _, Subtype.ext rfl⟩

theorem Listing.perm_image (A : Listing α) (f g : α → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ a, f (g a) = a) :
    (A.items.map f).Perm A.items :=
  perm_of_mem_iff (A.image f g hleft hright).nodup A.nodup
    (fun a => ⟨fun _ => A.full a, fun _ => (A.image f g hleft hright).full a⟩)

theorem Listing.count_image (A : Listing α) (f g : α → α)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ a, f (g a) = a) (p : α → Prop) :
    count A.items (fun a => p (f a)) = count A.items p := by
  unfold count
  rw [← total_map A.items f (fun a => indicator (p a))]
  exact total_perm (A.perm_image f g hleft hright) _

structure Bijection (α : Type) where
  f : α → α
  inv : α → α
  left : ∀ a, inv (f a) = a
  right : ∀ a, f (inv a) = a

namespace Bijection

def identity : Bijection α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm (e : Bijection α) : Bijection α := ⟨e.inv, e.f, e.right, e.left⟩

def compose (a b : Bijection α) : Bijection α :=
  ⟨fun x => a.f (b.f x), fun x => b.inv (a.inv x),
    fun _ => by simp [a.left, b.left], fun _ => by simp [b.right, a.right]⟩

theorem finj (e : Bijection α) {a b : α} (h : e.f a = e.f b) : a = b := by
  simpa only [e.left] using congrArg e.inv h

theorem iinj (e : Bijection α) {a b : α} (h : e.inv a = e.inv b) : a = b := e.symm.finj h

theorem ext_pair {a b : Bijection α} (h : a.f = b.f) (h' : a.inv = b.inv) : a = b := by
  cases a; cases b; cases h; cases h'; rfl

theorem compose_symm (e a : Bijection α) : e.symm.compose (e.compose a) = a := by
  apply ext_pair <;> funext x <;> simp [compose, symm, e.left]

def swap [DecidableEq α] (a b : α) : Bijection α := by
  let f := fun x => if x = a then b else if x = b then a else x
  have inv : ∀ x, f (f x) = x := by
    intro x
    by_cases hab : a = b
    · subst b; by_cases hx : x = a <;> simp [f, hx]
    · by_cases hx : x = a
      · subst x; simp [f, Ne.symm hab]
      · by_cases hy : x = b <;> simp [f, hx, hy]
  exact ⟨f, f, inv, inv⟩

@[simp] theorem swap_first [DecidableEq α] (a b : α) : (swap a b).f a = b := by
  simp [swap]

def extend (e : Bijection (Fin n)) : Bijection (Fin (n + 1)) :=
  ⟨Fin.cases 0 (fun i => (e.f i).succ), Fin.cases 0 (fun i => (e.inv i).succ),
    Fin.cases (by simp) (fun i => by simp [e.left]),
    Fin.cases (by simp) (fun i => by simp [e.right])⟩

noncomputable def finListing (n : Nat) : Listing (Bijection (Fin n)) :=
  let F := (Listing.fin n).functions n
  let valid (p : (Fin n → Fin n) × (Fin n → Fin n)) :=
    (∀ a, p.2 (p.1 a) = a) ∧ (∀ a, p.1 (p.2 a) = a)
  ((F.prod F).subtype valid).image
    (fun p => ⟨p.val.1, p.val.2, p.property.1, p.property.2⟩)
    (fun e => ⟨(e.f,e.inv), ⟨e.left,e.right⟩⟩)
    (fun p => by cases p; rfl) (fun e => by cases e; rfl)

end Bijection

theorem finColourTransport {α : Type} {n : Nat} (f g : Fin n → α)
    (h : ∀ c, count (indices n) (fun a => f a = c) = count (indices n) (fun a => g a = c)) :
    ∃ B : Bijection (Fin n), ∀ a, g (B.f a) = f a := by
  classical
  induction n with
  | zero => exact ⟨Bijection.identity, fun a => Fin.elim0 a⟩
  | succ n ih =>
    have hex : ∃ a : Fin (n+1), g a = f 0 := by
      apply Classical.byContradiction
      intro hn
      have hzero := count_zero (xs := indices (n+1)) (p := fun a => g a = f 0)
        (fun a _ he => hn ⟨a, he⟩)
      have hpos := h (f 0)
      rw [hzero] at hpos
      change indicator (f 0 = f 0) + _ = 0 at hpos
      simp [indicator] at hpos
    obtain ⟨a₀, ha₀⟩ := hex
    let e := Bijection.swap (0 : Fin (n+1)) a₀
    let g' := fun a => g (e.f a)
    have hfirst : g' 0 = f 0 := by simpa [g', e] using ha₀
    have hcounts (c : α) : count (indices n) (fun a => f a.succ = c) =
        count (indices n) (fun a => g' a.succ = c) := by
      have he := (Listing.fin (n+1)).count_image e.f e.inv e.left e.right (fun a => g a = c)
      change count (indices (n+1)) (fun a => g' a = c) = _ at he
      have hc := (h c).trans he.symm
      change indicator (f 0 = c) + total ((indices n).map Fin.succ) (fun a => indicator (f a = c)) =
        indicator (g' 0 = c) + total ((indices n).map Fin.succ) (fun a => indicator (g' a = c)) at hc
      rw [hfirst, total_map, total_map] at hc
      exact Nat.add_left_cancel hc
    obtain ⟨E, hE⟩ := ih (fun i => f i.succ) (fun i => g' i.succ) hcounts
    refine ⟨e.compose E.extend, Fin.cases ?_ (fun i => ?_)⟩
    · exact hfirst
    · simpa [Bijection.compose, Bijection.extend, g'] using hE i
end PairSeat
