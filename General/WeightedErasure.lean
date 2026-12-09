module

/- SPDX-License-Identifier: MIT -/
/-
Finite shifts, weighted trace optimizers, and counting transfers.
Adapted from thriller1982's holroyd-talbot-uniform-spiders (MIT, 2026),
Uniform/Erasure.lean and Uniform/Capacity.lean, with earlier shift lemmas
from holroyd-talbot-depth5 (MIT). No uniform-arm assumption is used here.
-/
public import Paired.Enumeration

@[expose] public section

namespace General.WeightedErasure
open PairSeat

def Related (has : α → ν → Prop) (A B : α) : Prop := ∃ v, has A v ∧ has B v

def Stable (F : List α) (eligible : α → Prop) (move : α → α) : Prop :=
  ∀ A ∈ F, eligible A → move A ∈ F

noncomputable def imageAt (F : List α) (eligible : α → Prop) (move : α → α) (A : α) : α := by
  classical
  exact if eligible A ∧ move A ∉ F then move A else A

noncomputable def shift (F : List α) (eligible : α → Prop) (move : α → α) : List α :=
  F.map (imageAt F eligible move)

theorem shift_nodup {F : List α} {eligible : α → Prop} {move : α → α}
    (hF : F.Nodup) (hinj : ∀ A B, eligible A → eligible B → move A = move B → A = B) :
    (shift F eligible move).Nodup := by
  classical
  apply nodup_map_on _ hF
  intro A hA B hB he
  simp only [imageAt] at he
  split at he <;> rename_i ha <;> split at he <;> rename_i hb
  · exact hinj A B ha.1 hb.1 he
  · exact False.elim (ha.2 (he ▸ hB))
  · exact False.elim (hb.2 (he.symm ▸ hA))
  · exact he

theorem shift_valid {F : List α} {valid eligible : α → Prop} {move : α → α}
    (hv : ∀ A ∈ F, valid A) (hm : ∀ A ∈ F, eligible A → valid (move A)) :
    ∀ A ∈ shift F eligible move, valid A := by
  intro B hB
  rcases List.mem_map.mp hB with ⟨A,hA,rfl⟩
  unfold imageAt
  split
  · rename_i h; exact hm A hA h.1
  · exact hv A hA

theorem shift_mass {F : List α} {eligible : α → Prop} {move : α → α} (w : α → Nat)
    (hm : ∀ A ∈ F, eligible A → w A ≤ w (move A)) :
    total F w ≤ total (shift F eligible move) w := by
  rw [shift, total_map]
  apply total_mono
  intro A hA
  unfold imageAt
  split
  · rename_i h; exact hm A hA h.1
  · exact Nat.le_refl _

theorem shift_potential {F : List α} {eligible : α → Prop} {move : α → α} (bad : α → Nat)
    (hn : ¬ Stable F eligible move)
    (hm : ∀ A ∈ F, eligible A → bad (move A) < bad A) :
    total (shift F eligible move) bad < total F bad := by
  classical
  rw [shift, total_map]
  apply total_lt
  · intro A hA
    unfold imageAt
    split
    · rename_i h; exact Nat.le_of_lt (hm A hA h.1)
    · exact Nat.le_refl _
  · have hh : ∃ A ∈ F, eligible A ∧ move A ∉ F := by
      apply Classical.byContradiction
      intro hl
      apply hn
      intro A hA he
      apply Classical.byContradiction
      intro hno
      exact hl ⟨A,hA,he,hno⟩
    obtain ⟨A,hA,he,hnm⟩ := hh
    exact ⟨A,hA,by simpa [imageAt, he, hnm] using hm A hA he⟩

theorem shift_intersects {has : α → ν → Prop} {F : List α}
    {eligible : α → Prop} {move : α → α} (src dst : ν)
    (hF : ∀ A ∈ F, ∀ B ∈ F, Related has A B)
    (hE : ∀ A ∈ F, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v)) :
    ∀ A ∈ shift F eligible move, ∀ B ∈ shift F eligible move, Related has A B := by
  classical
  have one {A B : α} (hA : A ∈ F) (hB : B ∈ F) (he : eligible A)
      (hs : eligible B → move B ∈ F) : Related has (move A) B := by
    by_cases hdst : has B dst
    · exact ⟨dst,(hmove A hA he dst).mpr (.inl rfl),hdst⟩
    by_cases hsrc : has B src
    · have hBE := (hE B hB).mpr ⟨hsrc, hdst⟩
      obtain ⟨v,hvA,hvB⟩ := hF A hA (move B) (hs hBE)
      rcases (hmove B hB hBE v).mp hvB with h | h
      · exact False.elim ((hE A hA).mp he |>.2 (h ▸ hvA))
      · exact ⟨v,(hmove A hA he v).mpr (.inr ⟨h.1,hvA⟩),h.2⟩
    · obtain ⟨v,hvA,hvB⟩ := hF A hA B hB
      exact ⟨v,(hmove A hA he v).mpr (.inr ⟨fun h => hsrc (h ▸ hvB),hvA⟩),hvB⟩
  intro F1 hF1 F2 hF2
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hF1
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hF2
  simp only [imageAt]
  split <;> rename_i ha <;> split <;> rename_i hb
  · exact ⟨dst,(hmove A hA ha.1 dst).mpr (.inl rfl),(hmove B hB hb.1 dst).mpr (.inl rfl)⟩
  · exact one hA hB ha.1 (fun h => Classical.byContradiction fun hn => hb ⟨h,hn⟩)
  · obtain ⟨v,hvB,hvA⟩ := one hB hA hb.1
      (fun h => Classical.byContradiction fun hn => ha ⟨h,hn⟩)
    exact ⟨v,hvA,hvB⟩
  · exact hF A hA B hB

/-- Iterate possibly different shifts while a natural-valued potential decreases. -/
theorem stabilize {good : List α → Prop} {closed : List α → Prop} (w bad : α → Nat)
    (hstep : ∀ F, good F → ¬ closed F →
      ∃ G, good G ∧ total F w ≤ total G w ∧ total G bad < total F bad)
    {F : List α} (hF : good F) :
    ∃ G, good G ∧ closed G ∧ total F w ≤ total G w := by
  let motive : Nat → Prop := fun n => ∀ H, total H bad = n → good H →
    ∃ G, good G ∧ closed G ∧ total H w ≤ total G w
  have all (n : Nat) : motive n := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro H hh hg
      by_cases hc : closed H
      · exact ⟨H,hg,hc,Nat.le_refl _⟩
      · obtain ⟨J,hJ,hwt,hdec⟩ := hstep H hg hc
        obtain ⟨G,hG,hC,hW⟩ := ih (total J bad) (hh ▸ hdec) J rfl hJ
        exact ⟨G,hG,hC,Nat.le_trans hwt hW⟩
  exact all (total F bad) F rfl hF


/-- Admissibility for a finite nonnegative weighted intersection problem. -/
def WeightedGood {α : Type} (inter : α → α → Prop) (valid : α → Prop)
    (w : α → Nat) (F : List α) : Prop :=
  F.Nodup ∧ (∀ a ∈ F, valid a ∧ 0 < w a) ∧ (∀ a ∈ F, ∀ b ∈ F, inter a b)

private theorem attain_bounded_nat (p : Nat → Prop) (hzero : p 0) (N : Nat)
    (hb : ∀ n, p n → n ≤ N) : ∃ n, p n ∧ ∀ k, p k → k ≤ n := by
  induction N with
  | zero => exact ⟨0, hzero, hb⟩
  | succ N ih =>
    classical
    by_cases h : p (N + 1)
    · exact ⟨N + 1, h, hb⟩
    · apply ih
      intro k hk
      have hle := hb k hk
      have hne : k ≠ N + 1 := fun e => h (e ▸ hk)
      omega

private theorem le_total_of_mem {xs : List α} {a : α} (ha : a ∈ xs) (w : α → Nat) :
    w a ≤ total xs w := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp ha with e | h
    · rw [e]; omega
    · have h' := ih h
      omega

/-- Finite admissible families have a maximum total integer weight. -/
theorem weighted_maximum {α : Type} (U : Listing α) (inter : α → α → Prop)
    (valid : α → Prop) (w : α → Nat) :
    ∃ F, WeightedGood inter valid w F ∧
      ∀ F', WeightedGood inter valid w F' → total F' w ≤ total F w := by
  let p := fun n => ∃ F, WeightedGood inter valid w F ∧ total F w = n
  have hzero : p 0 := ⟨[], by simp [WeightedGood], rfl⟩
  have hb (n : Nat) (hn : p n) : n ≤ U.items.length * total U.items w := by
    obtain ⟨F, hF, rfl⟩ := hn
    have hc := length_le_of_subset hF.1 (fun a _ => U.full a)
    have hw : total F w ≤ total F (fun _ => total U.items w) :=
      total_mono fun a _ => le_total_of_mem (U.full a) w
    rw [total_const] at hw
    exact Nat.le_trans hw (Nat.mul_le_mul_right _ hc)
  obtain ⟨n, ⟨F, hF, rfl⟩, h⟩ := attain_bounded_nat p hzero _ hb
  exact ⟨F, hF, fun G hG => h _ ⟨G, hG, rfl⟩⟩

/-- Partition the total mass of a list into a selected part and its complement. -/
private theorem total_partition (F : List α) (p : α → Prop) (w : α → Nat) :
    total (select F p) w + total (select F (fun a => ¬ p a)) w = total F w := by
  classical
  rw [total_select, total_select, ← total_add]
  apply total_congr_on
  intro a _
  by_cases h : p a <;> simp [indicator, h]

private theorem same_other_bool {a b c : Bool} (hb : a ≠ b) (hc : a ≠ c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Restricting to a duplicate-free subcollection cannot increase Nat weight. -/
theorem total_le_of_subset {α : Type} {xs ys : List α} (hd : xs.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) (w : α → Nat) : total xs w ≤ total ys w := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have hm := hsub a (.head xs)
    have hnd := List.nodup_cons.mp hd
    have hh := ih hnd.2 (ys := ys.erase a) (fun b hb => by
      have hne : b ≠ a := fun e => hnd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (hsub b (.tail a hb)))
    rw [total_perm (List.perm_cons_erase hm) w, total_cons, total_cons]
    exact Nat.add_le_add_left hh _

/-- Decompose exact integer weight into disjoint fibres over an image enumeration. -/
theorem total_split_weighted_fibres {α β : Type} {F : List α} {O : List β}
    (ho : O.Nodup) (f : α → β) (hf : ∀ a ∈ F, f a ∈ O) (w : α → Nat) :
    total F w = total O (fun b => total (select F (fun a => b = f a)) w) := by
  symm
  calc
    _ = total O (fun b => total F (fun a => indicator (b = f a) * w a)) :=
      total_congr_on (fun b _ => total_select F (fun a => b = f a) w)
    _ = total F (fun a => total O (fun b => indicator (b = f a) * w a)) :=
      total_comm O F _
    _ = total F w := by
      apply total_congr_on
      intro a ha
      rw [total_scale]
      change count O (fun b => b = f a) * w a = w a
      rw [count_once ho (hf a ha)]
      simp

/-- Bound projected mass by all possible fibres in a finite universe. -/
theorem total_projected_mass_le {α β : Type} (U : Listing α)
    {F : List α} {O : List β} (hF : F.Nodup) (ho : O.Nodup)
    (f : α → β) (hf : ∀ a ∈ F, f a ∈ O) (w : α → Nat) :
    total F w ≤ total O (fun b => total (select U.items (fun a => b = f a)) w) := by
  rw [total_split_weighted_fibres ho f hf w]
  apply total_mono
  intro b _
  exact total_le_of_subset (nodup_select hF _) (fun a ha =>
    mem_select.mpr ⟨U.full a, (mem_select.mp ha).2⟩) w

/-- Drop zero contributions without changing mass or admissibility conditions. -/
theorem weighted_positive_filter {α : Type} (inter : α → α → Prop) (valid : α → Prop)
    (w : α → Nat) (F : List α) (hF : F.Nodup)
    (hv : ∀ a ∈ F, valid a) (hi : ∀ a ∈ F, ∀ b ∈ F, inter a b) :
    WeightedGood inter valid w (select F (fun a => 0 < w a)) ∧
      total (select F (fun a => 0 < w a)) w = total F w := by
  classical
  constructor
  · exact ⟨nodup_select hF _, (fun a h => ⟨hv a (mem_select.mp h).1,(mem_select.mp h).2⟩),
      fun a ha b hb => hi a (mem_select.mp ha).1 b (mem_select.mp hb).1⟩
  · rw [total_select]
    apply total_congr_on
    intro a _
    by_cases h : 0 < w a
    · simp [indicator,h]
    · have hzero : w a = 0 := by omega
      simp [indicator,hzero]


/-- A maximum-weight family chosen to have minimum potential among all maximizers. -/
def Optimal (inter : α → α → Prop) (valid : α → Prop) (w bad : α → Nat) (F : List α) : Prop :=
  WeightedGood inter valid w F ∧
  ∀ G, WeightedGood inter valid w G → total F w ≤ total G w →
    total G w = total F w ∧ total F bad ≤ total G bad

theorem weighted_optimum {α : Type} (U : Listing α) (inter : α → α → Prop)
    (valid : α → Prop) (w bad : α → Nat) :
    ∃ F, Optimal inter valid w bad F := by
  obtain ⟨H, hg, hm⟩ := weighted_maximum U inter valid w
  let p := fun n => ∃ G, WeightedGood inter valid w G ∧ total G w = total H w ∧ total G bad = n
  have least (n : Nat) (hn : p n) : ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases hl : ∃ j, j < n ∧ p j
      · obtain ⟨j, hj, hp⟩ := hl
        exact ih j hj hp
      · exact ⟨n, hn, fun j hp => by
          apply Classical.byContradiction
          intro hh
          exact hl ⟨j, by omega, hp⟩⟩
  obtain ⟨k, ⟨F, hF, hw, hbad⟩, h⟩ := least _ ⟨H, hg, rfl, rfl⟩
  refine ⟨F, hF, ?_⟩
  intro G hG hGe
  have he : total G w = total H w := Nat.le_antisymm (hm G hG) (hw ▸ hGe)
  exact ⟨he.trans hw.symm, hbad.symm ▸ h _ ⟨G, hG, he, rfl⟩⟩

theorem optimal_stable {α ν : Type} {has : α → ν → Prop}
    {valid eligible : α → Prop} {move : α → α} {w bad : α → Nat} {F : List α}
    (src dst : ν) (opt : Optimal (Related has) valid w bad F)
    (hE : ∀ A ∈ F, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v))
    (hinj : ∀ A B, eligible A → eligible B → move A = move B → A = B)
    (hv : ∀ A ∈ F, eligible A → valid (move A))
    (hm : ∀ A ∈ F, eligible A → w A ≤ w (move A))
    (hb : ∀ A ∈ F, eligible A → bad (move A) < bad A) :
    Stable F eligible move := by
  classical
  apply Classical.byContradiction
  intro hn
  have hg : WeightedGood (Related has) valid w (shift F eligible move) := by
    refine ⟨shift_nodup opt.1.1 hinj, ?_, shift_intersects src dst opt.1.2.2 hE hmove⟩
    exact shift_valid opt.1.2.1 (fun A hA hEa => ⟨hv A hA hEa,
      Nat.lt_of_lt_of_le (opt.1.2.1 A hA).2 (hm A hA hEa)⟩)
  have hc := (opt.2 _ hg (shift_mass w hm)).2
  have hd := shift_potential bad hn hb
  omega

/-- Stable shifting gives a two-coloring of each disjoint-erasure pair.
    The self-pair case is included. -/
theorem erasure_conflict_bichromatic {α ν : Type} {has : α → ν → Prop}
    {F : List α} {eligible : α → Prop} {move erase : α → α} (src dst : ν)
    (hne : src ≠ dst) (hF : ∀ A ∈ F, ∀ B ∈ F, Related has A B)
    (hE : ∀ A ∈ F, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A ∈ F, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v))
    (herase : ∀ A v, has (erase A) v ↔ v ≠ src ∧ has A v)
    (hs : Stable F eligible move) {A B : α} (hA : A ∈ F) (hB : B ∈ F)
    (hbad : ¬ Related has (erase A) (erase B)) :
    has A src ∧ has B src ∧ (has A dst ↔ ¬ has B dst) := by
  classical
  have hno {v : ν} (hv : v ≠ src) (ha : has A v) (hb : has B v) : False :=
    hbad ⟨v, (herase A v).mpr ⟨hv, ha⟩, (herase B v).mpr ⟨hv, hb⟩⟩
  obtain ⟨v, ha, hb⟩ := hF A hA B hB
  have e : v = src := Classical.byContradiction fun hv => hno hv ha hb
  have hsa : has A src := e ▸ ha
  have hsb : has B src := e ▸ hb
  refine ⟨hsa, hsb, fun ha hb => hno hne.symm ha hb, ?_⟩
  intro hbd
  apply Classical.byContradiction
  intro had
  have he : eligible A := (hE A hA).mpr ⟨hsa, had⟩
  obtain ⟨u, hma, hbu⟩ := hF (move A) (hs A hA he) B hB
  rcases (hmove A hA he u).mp hma with hd | ⟨hu, hua⟩
  · exact hbd (hd ▸ hbu)
  · exact hno hu hua hbu

/-- Aggregate all nonisolated conflict vertices by color. An exchange may
    replace the lighter bucket by any new admissible family whose members
    extend a trimmed heavy-bucket trace and avoid one conflict neighbor. -/
theorem erasure_intersects_of_exchange {α ν : Type} (has : α → ν → Prop)
    (F : List α) (w : α → Nat) (valid : α → Prop) (src : ν) (erase : α → α)
    (side : α → Bool)
    (herase : ∀ A v, has (erase A) v ↔ v ≠ src ∧ has A v)
    (hcolor : ∀ A ∈ F, ∀ B ∈ F, ¬ Related has (erase A) (erase B) → side A ≠ side B)
    (hopt : Optimal (Related has) valid w (fun A => indicator (has A src)) F)
    (hgen : let incident := fun A => ∃ B ∈ F, ¬ Related has (erase A) (erase B)
            ∀ s : Bool, let X := select F (fun A => incident A ∧ side A = s)
            ∃ J : List α, J.Nodup ∧ total X w ≤ total J w ∧
              ∀ C ∈ J, valid C ∧ 0 < w C ∧ ¬ has C src ∧
                ∃ A ∈ X, (∀ v, has (erase A) v → has C v) ∧
                  ∃ B ∈ F, ¬ Related has (erase A) (erase B) ∧ ¬ Related has C B) :
    ∀ A ∈ F, ∀ B ∈ F, Related has (erase A) (erase B) := by
  classical
  intro A hA B hB
  apply Classical.byContradiction
  intro hbad
  have sym {a b : α} : Related has a b → Related has b a := by
    rintro ⟨v, h₁, h₂⟩
    exact ⟨v, h₂, h₁⟩
  let incident := fun a => ∃ b ∈ F, ¬ Related has (erase a) (erase b)
  let bucket := fun s : Bool => select F (fun A => incident A ∧ side A = s)
  let bad := fun C => indicator (has C src)
  have both {a b : α} (ha : a ∈ F) (hb : b ∈ F)
      (hn : ¬ Related has (erase a) (erase b)) : has a src ∧ has b src := by
    obtain ⟨v, hv₁, hv₂⟩ := hopt.1.2.2 a ha b hb
    have e : v = src := Classical.byContradiction fun h =>
      hn ⟨v, (herase a v).mpr ⟨h, hv₁⟩, (herase b v).mpr ⟨h, hv₂⟩⟩
    exact ⟨e ▸ hv₁, e ▸ hv₂⟩
  have nonempty (s : Bool) : ∃ a, a ∈ bucket s := by
    by_cases h : side A = s
    · exact ⟨A, mem_select.mpr ⟨hA, ⟨B,hB,hbad⟩, h⟩⟩
    · exact ⟨B, mem_select.mpr ⟨hB, ⟨A,hA,fun hh => hbad (sym hh)⟩,
        same_other_bool (hcolor A hA B hB hbad) h⟩⟩
  have contradiction (s t : Bool) (hst : s ≠ t)
      (hwt : total (bucket t) w ≤ total (bucket s) w) : False := by
    let X := bucket s
    let Y := bucket t
    let K := select F (fun a => ¬ (incident a ∧ side a = t))
    obtain ⟨J, hJn, hJweight, hJ⟩ := hgen s
    change total X w ≤ total J w at hJweight
    have info {c : α} (hc : c ∈ J) := hJ c hc
    have fresh {c : α} (hc : c ∈ J) : c ∉ F := by
      intro hcf
      obtain ⟨a, _, _, b, hbf, _, hnb⟩ := (info hc).2.2.2
      exact hnb (hopt.1.2.2 c hcf b hbf)
    have hx {a : α} (ha : a ∈ X) : a ∈ F ∧ incident a ∧ side a = s := mem_select.mp ha
    have hk {a : α} (ha : a ∈ K) : a ∈ F ∧ ¬ (incident a ∧ side a = t) := mem_select.mp ha
    have cross {c a : α} (hc : c ∈ J) (ha : a ∈ K) : Related has c a := by
      obtain ⟨b, hb, hsub, _⟩ := (info hc).2.2.2
      apply Classical.byContradiction
      intro hna
      have htrim : ¬ Related has (erase b) (erase a) := by
        rintro ⟨v, hvb, hva⟩
        exact hna ⟨v, hsub v hvb, ((herase a v).mp hva).2⟩
      have hba := hcolor b (hx hb).1 a (hk ha).1 htrim
      have hsta : s ≠ side a := (hx hb).2.2 ▸ hba
      exact (hk ha).2 ⟨⟨b, (hx hb).1, fun h => htrim (sym h)⟩,
        same_other_bool hsta hst⟩
    have newNew {c d : α} (hc : c ∈ J) (hd : d ∈ J) : Related has c d := by
      obtain ⟨a, ha, hsub₁, _⟩ := (info hc).2.2.2
      obtain ⟨b, hb, hsub₂, _⟩ := (info hd).2.2.2
      have hrel : Related has (erase a) (erase b) := Classical.byContradiction fun hn =>
        hcolor a (hx ha).1 b (hx hb).1 hn ((hx ha).2.2.trans (hx hb).2.2.symm)
      obtain ⟨v, h₁, h₂⟩ := hrel
      exact ⟨v, hsub₁ v h₁, hsub₂ v h₂⟩
    have hG : WeightedGood (Related has) valid w (J ++ K) := by
      refine ⟨List.pairwise_append.mpr ⟨hJn, nodup_select hopt.1.1 _, ?_⟩, ?_, ?_⟩
      · intro c hc d hd e
        exact fresh hc (e ▸ (hk hd).1)
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact ⟨(info h).1, (info h).2.1⟩
        · exact hopt.1.2.1 a (hk h).1
      · intro a ha b hb
        rcases List.mem_append.mp ha with h₁ | h₁ <;> rcases List.mem_append.mp hb with h₂ | h₂
        · exact newNew h₁ h₂
        · exact cross h₁ h₂
        · exact sym (cross h₂ h₁)
        · exact hopt.1.2.2 a (hk h₁).1 b (hk h₂).1
    have hpart : total Y w + total K w = total F w := total_partition F _ w
    have hwtG : total F w ≤ total (J ++ K) w := by
      rw [total_append, ← hpart]
      change total Y w ≤ total X w at hwt
      omega
    have hpartbad : total Y bad + total K bad = total F bad := total_partition F _ bad
    have hJbad : total J bad = 0 := by
      calc
        total J bad = total J (fun _ => 0) := total_congr_on (fun c hc => by
          simp [bad, indicator, (info hc).2.2.1])
        _ = 0 := by rw [total_const]; simp
    have hYbad : 0 < total Y bad := by
      obtain ⟨a, ha⟩ := nonempty t
      obtain ⟨haf, ⟨b, hbf, hn⟩, _⟩ :
          a ∈ F ∧ incident a ∧ side a = t := mem_select.mp ha
      have h := le_total_of_mem ha bad
      have e : bad a = 1 := by simp [bad, indicator, (both haf hbf hn).1]
      change bad a ≤ total Y bad at h
      omega
    have hz := (hopt.2 _ hG hwtG).2
    change total F bad ≤ total (J ++ K) bad at hz
    rw [total_append] at hz
    omega
  by_cases h : total (bucket false) w ≤ total (bucket true) w
  · exact contradiction true false (by decide) h
  · exact contradiction false true (by decide) (by omega)

/-- Passing to the erased image loses no total mass when erased traces receive
    the sum of all old-fibre weights, not just those in the chosen family. -/
theorem erasure_preserves_mass {α β : Type} (U : Listing α) (V : Listing β)
    {F : List α} (hF : F.Nodup) (erase : α → β) (w : α → Nat) (inter : β → β → Prop)
    (hi : ∀ a ∈ F, ∀ b ∈ F, inter (erase a) (erase b))
    (hpos : ∀ a ∈ F, 0 < w a) :
    ∃ G : List β, WeightedGood inter (fun _ => True)
      (fun b => total (select U.items (fun a => b = erase a)) w) G ∧
      total F w ≤ total G (fun b => total (select U.items (fun a => b = erase a)) w) := by
  let G := select V.items (fun b => ∃ a ∈ F, erase a = b)
  have hn : G.Nodup := nodup_select V.nodup _
  refine ⟨G, ⟨hn, ?_, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨a, ha, e⟩ := (mem_select.mp hb).2
    have hm : a ∈ select U.items (fun a => b = erase a) :=
      mem_select.mpr ⟨U.full a, e.symm⟩
    exact ⟨True.intro, Nat.lt_of_lt_of_le (hpos a ha) (le_total_of_mem hm w)⟩
  · intro b hb c hc
    obtain ⟨a, ha, e⟩ := (mem_select.mp hb).2
    obtain ⟨d, hd, f⟩ := (mem_select.mp hc).2
    simpa only [e, f] using hi a ha d hd
  · exact total_projected_mass_le U hF hn erase (fun a ha =>
      mem_select.mpr ⟨V.full _, a, ha, rfl⟩) w

noncomputable def completionWeight (objects : List α) (project : α → β) (b : β) : Nat :=
  count objects (fun a => project a = b)

theorem completion_mass (V : Listing β) (objects : List α)
    (project : α → β) {X : List β} (hn : X.Nodup) :
    (select objects (fun a => project a ∈ X)).length =
      total X (completionWeight objects project) := by
  rw [← count_length,
    count_split_fibres V.nodup project (fun a _ => V.full (project a)) (fun b => b ∈ X)]
  exact total_perm (perm_of_mem_iff (nodup_select V.nodup _) hn (fun b =>
    ⟨fun h => (mem_select.mp h).2, fun h => mem_select.mpr ⟨V.full b, h⟩⟩)) _

/-- Distinct objects of sufficient cardinality give valid replacement traces.
    Different objects projecting to the same trace are counted in its fibre,
    while the replacement trace list itself is duplicate-free. -/
theorem exchange_from_completed_objects (V : Listing β) (objects targets : List α)
    (project : α → β) {X : List β} (hx : X.Nodup)
    (ht : targets.Nodup) (hsub : ∀ a ∈ targets, a ∈ objects)
    (hcard : (select objects (fun a => project a ∈ X)).length ≤ targets.length)
    (good : β → Prop) (hg : ∀ a ∈ targets, good (project a)) :
    ∃ J : List β, J.Nodup ∧ total X (completionWeight objects project) ≤
      total J (completionWeight objects project) ∧
       ∀ b ∈ J, good b ∧ 0 < completionWeight objects project b := by
  let J := select V.items (fun b => ∃ a ∈ targets, project a = b)
  have hn : J.Nodup := nodup_select V.nodup _
  have hcover (a : α) (ha : a ∈ targets) : project a ∈ J :=
    mem_select.mpr ⟨V.full _, a, ha, rfl⟩
  have hlength : (select targets (fun a => project a ∈ J)).length = targets.length := by
    exact (perm_of_mem_iff (nodup_select ht _) ht (fun a =>
      ⟨fun h => (mem_select.mp h).1, fun h => mem_select.mpr ⟨h, hcover a h⟩⟩)).length_eq
  refine ⟨J, hn, ?_, ?_⟩
  · rw [← completion_mass V objects project hx]
    apply Nat.le_trans hcard
    rw [← hlength, completion_mass V targets project hn]
    apply total_mono
    intro b _
    simp only [completionWeight, count_length]
    exact length_le_of_subset (nodup_select ht _) (fun a ha =>
      mem_select.mpr ⟨hsub a (mem_select.mp ha).1, (mem_select.mp ha).2⟩)
  · intro b hb
    obtain ⟨a, ha, he⟩ := (mem_select.mp hb).2
    have hm : a ∈ select objects (fun c => project c = b) :=
      mem_select.mpr ⟨hsub a ha, he⟩
    refine ⟨he ▸ hg a ha, ?_⟩
    rw [completionWeight, count_length]
    have h := length_le_of_subset (by simp : [a].Nodup)
      (fun c hc => by
        have hca : c = a := by simpa using hc
        exact hca.symm ▸ hm)
    change 1 ≤ _ at h
    omega

/-- The completion count after erasing labels is the sum of the old
    completion counts over exactly the traces having that erased image. -/
theorem completionWeight_erase (V : Listing β) (objects : List α)
    (project : α → β) (erase : β → γ) (c : γ) :
    completionWeight objects (fun a => erase (project a)) c =
      total (select V.items (fun b => c = erase b)) (completionWeight objects project) := by
  unfold completionWeight
  calc
    count objects (fun a => erase (project a) = c) =
        count objects (fun a => c = erase (project a)) := count_congr (fun _ _ => eq_comm)
    _ = _ := count_split_fibres V.nodup project
      (fun a _ => V.full (project a)) (fun b => c = erase b)

/-- A family with intersecting erased images can be transferred to the final
    projection weights without assuming the erasure map is injective. -/
theorem erasure_preserves_completion_mass (U : Listing β) (V : Listing γ)
    (objects : List α) (project : α → β) (erase : β → γ)
    {F : List β} (hn : F.Nodup) (inter : γ → γ → Prop)
    (hi : ∀ a ∈ F, ∀ b ∈ F, inter (erase a) (erase b))
    (hpos : ∀ a ∈ F, 0 < completionWeight objects project a) :
    ∃ G : List γ, WeightedGood inter (fun _ => True)
      (completionWeight objects (fun a => erase (project a))) G ∧
      total F (completionWeight objects project) ≤
        total G (completionWeight objects (fun a => erase (project a))) := by
  obtain ⟨G, hg, hw⟩ :=
    erasure_preserves_mass U V hn erase (completionWeight objects project) inter hi hpos
  have he : completionWeight objects (fun a => erase (project a)) =
      (fun c => total (select U.items (fun b => c = erase b)) (completionWeight objects project)) :=
    funext (completionWeight_erase U objects project erase)
  exact ⟨G, he.symm ▸ hg, he.symm ▸ hw⟩

/-- Finite weighted transfer: the matrix entries may encode parallel
transformations. Its row and column conditions refer to the same matrix. -/
theorem card_le_of_matrix {α β : Type} (sources : List α) (targets : List β)
    (K : Nat) (positive : 0 < K) (mass : α → β → Nat)
    (rows : ∀ a ∈ sources, K ≤ total targets (mass a))
    (columns : ∀ b ∈ targets, total sources (fun a => mass a b) ≤ K) :
    sources.length ≤ targets.length := by
  have hr := total_mono (f := fun _ => K)
    (g := fun a => total targets (mass a)) rows
  have hc := total_mono (f := fun b => total sources (fun a => mass a b))
    (g := fun _ => K) columns
  rw [total_const, total_comm sources targets mass] at hr
  rw [total_const] at hc
  apply Nat.le_of_mul_le_mul_left (c := K) _ positive
  simpa only [Nat.mul_comm K] using Nat.le_trans hr hc

/-- Each list entry is one episode, so repeated endpoints are allowed.
An episode may be given an arbitrary integral mass. -/
noncomputable def fibreMass {ι σ : Type} (edges : List ι)
    (endpoint : ι → σ) (weight : ι → Nat) (a : σ) : Nat :=
  total edges (fun e => indicator (endpoint e = a) * weight e)

theorem endpoint_total {ι σ : Type} {objects : List σ} (unique : objects.Nodup)
    (edges : List ι) (endpoint : ι → σ) (weight : ι → Nat)
    (covered : ∀ e ∈ edges, endpoint e ∈ objects) :
    total objects (fibreMass edges endpoint weight) = total edges weight := by
  unfold fibreMass
  rw [total_comm]
  apply total_congr_on
  intro e he
  rw [total_scale, ← count]
  have heq : count objects (fun x => endpoint e = x) = count objects (fun x => x = endpoint e) :=
    count_congr fun _ _ => eq_comm
  rw [heq, count_once unique (covered e he), Nat.one_mul]

theorem card_le_of_transfer {ι α β : Type} {sources : List α} {targets : List β}
    (source_unique : sources.Nodup) (target_unique : targets.Nodup)
    (edges : List ι) (source : ι → α) (target : ι → β) (weight : ι → Nat)
    (source_mem : ∀ e ∈ edges, source e ∈ sources)
    (target_mem : ∀ e ∈ edges, target e ∈ targets)
    (K : Nat) (positive : 0 < K)
    (row : ∀ a ∈ sources, K ≤ fibreMass edges source weight a)
    (column : ∀ b ∈ targets, fibreMass edges target weight b ≤ K) :
    sources.length ≤ targets.length := by
  have hl := total_mono (f := fun _ => K) row
  have hu := total_mono (g := fun _ => K) column
  rw [total_const, endpoint_total source_unique edges source weight source_mem] at hl
  rw [total_const, endpoint_total target_unique edges target weight target_mem] at hu
  apply Nat.le_of_mul_le_mul_left (c := K) _ positive
  simpa only [Nat.mul_comm K] using Nat.le_trans hl hu


/-- Labels induce a two-coloring, not an algorithm for finding components. -/
noncomputable def labelColour {β ν : Type} (has : β → ν → Prop)
    (dst : ν) (A : β) : Bool := @decide (has A dst) (Classical.propDecidable _)

theorem labelColour_true {β ν : Type} (has : β → ν → Prop)
    (dst : ν) (A : β) : labelColour has dst A = true ↔ has A dst := by
  classical
  by_cases h : has A dst <;> simp [labelColour, h]

/-- Every filtered replacement incidence has enough targets if all rows have
    at least K choices and no target has more than K predecessors. -/
theorem incidence_targets {α β : Type} (sources : List α) (objects : List β)
    (hn : objects.Nodup) (next : α → β → Prop) (K : Nat) (hK : 0 < K)
    (hr : ∀ a ∈ sources, K ≤ count objects (next a))
    (hc : ∀ b ∈ objects, count sources (fun a => next a b) ≤ K) :
    ∃ targets : List β, targets.Nodup ∧ sources.length ≤ targets.length ∧
      ∀ b ∈ targets, b ∈ objects ∧ ∃ a ∈ sources, next a b := by
  let targets := select objects (fun b => ∃ a ∈ sources, next a b)
  refine ⟨targets, nodup_select hn _, ?_, fun _ h => mem_select.mp h⟩
  apply card_le_of_matrix sources targets K hK (fun a b => indicator (next a b))
  · intro a ha
    unfold targets
    rw [total_select]
    refine Nat.le_trans (hr a ha) (Nat.le_of_eq ?_)
    apply total_congr_on
    intro b _
    by_cases h : next a b
    · simp [indicator, h, show ∃ u ∈ sources, next u b from ⟨a, ha, h⟩]
    · simp [indicator, h]
  · intro b hb
    exact hc b (mem_select.mp hb).1

/-- One complete transition between projections, with geometric obligations
    exposed exactly at the interface. Replacement objects come from the
    same rank universe; they need not have distinct traces. Aggregating the
    heavier color across all nonisolated vertices avoids component machinery. -/
theorem erase_completion_stage {α β ν : Type} (V : Listing β) (objects : List α)
    (project : α → β) (has : β → ν → Prop) (src dst : ν) (hne : src ≠ dst)
    (eligible : β → Prop) (move erase : β → β)
    (hE : ∀ A, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v))
    (hinj : ∀ A B, eligible A → eligible B → move A = move B → A = B)
    (herase : ∀ A v, has (erase A) v ↔ v ≠ src ∧ has A v)
    (hmass : ∀ A, eligible A → 0 < completionWeight objects project A →
      completionWeight objects project A ≤ completionWeight objects project (move A))
    (hobjects : ∀ F, Optimal (Related has) (fun _ => True) (completionWeight objects project)
        (fun A => indicator (has A src)) F → Stable F eligible move →
      ∀ s : Bool,
        let X := select F (fun A => (∃ B ∈ F, ¬ Related has (erase A) (erase B)) ∧
          labelColour has dst A = s)
        ∃ targets : List α, targets.Nodup ∧ (∀ a ∈ targets, a ∈ objects) ∧
          (select objects (fun a => project a ∈ X)).length ≤ targets.length ∧
          ∀ a ∈ targets, ¬ has (project a) src ∧
            ∃ A ∈ X, (∀ v, has (erase A) v → has (project a) v) ∧
              ∃ B ∈ F, ¬ Related has (erase A) (erase B) ∧ ¬ Related has (project a) B)
    {G : List β}
    (hG : WeightedGood (Related has) (fun _ => True) (completionWeight objects project) G) :
    ∃ H, WeightedGood (Related has) (fun _ => True)
      (completionWeight objects (fun a => erase (project a))) H ∧
      total G (completionWeight objects project) ≤
        total H (completionWeight objects (fun a => erase (project a))) := by
  classical
  obtain ⟨F, opt⟩ := weighted_optimum V (Related has) (fun _ => True)
    (completionWeight objects project) (fun A => indicator (has A src))
  have hs : Stable F eligible move := by
    refine optimal_stable src dst opt (fun A _ => hE A) (fun A _ => hmove A)
      hinj (fun _ _ _ => True.intro)
      (fun A hA he => hmass A he (opt.1.2.1 A hA).2) ?_
    intro A _ he
    have old := ((hE A).mp he).1
    have new : ¬ has (move A) src := by
      intro h
      rcases (hmove A he src).mp h with h | h
      · exact hne h
      · exact h.1 rfl
    simp [indicator, old, new]
  have hcolor : ∀ A ∈ F, ∀ B ∈ F, ¬ Related has (erase A) (erase B) →
      labelColour has dst A ≠ labelColour has dst B := by
    intro A hA B hB hn e
    have h := (erasure_conflict_bichromatic src dst hne opt.1.2.2
      (fun A _ => hE A) (fun A _ => hmove A) herase hs hA hB hn).2.2
    have he : has A dst ↔ has B dst := by
      rw [← labelColour_true has dst A, ← labelColour_true has dst B, e]
    by_cases hd : has A dst
    · exact (h.mp hd) (he.mp hd)
    · exact hd (h.mpr (fun hb => hd (he.mpr hb)))
  have hi := erasure_intersects_of_exchange has F (completionWeight objects project)
    (fun _ => True) src erase (labelColour has dst) herase hcolor opt (by
      dsimp only
      intro s
      let X := select F (fun A => (∃ B ∈ F, ¬ Related has (erase A) (erase B)) ∧
        labelColour has dst A = s)
      obtain ⟨targets, ht, hsub, hcard, hgeom⟩ := hobjects F opt hs s
      let good := fun C => ¬ has C src ∧
        ∃ A ∈ X, (∀ v, has (erase A) v → has C v) ∧
          ∃ B ∈ F, ¬ Related has (erase A) (erase B) ∧ ¬ Related has C B
      obtain ⟨J, hJn, hJw, hJ⟩ := exchange_from_completed_objects V objects targets project
        (nodup_select opt.1.1 _ : X.Nodup) ht hsub hcard good hgeom
      exact ⟨J, hJn, hJw, fun C hc => ⟨True.intro, (hJ C hc).2, (hJ C hc).1⟩⟩)
  obtain ⟨H, hH, hw⟩ := erasure_preserves_completion_mass V V objects project erase opt.1.1
    (Related has) hi (fun A hA => (opt.1.2.1 A hA).2)
  have hg : total G (completionWeight objects project) ≤
      total F (completionWeight objects project) := by
    by_cases h : total F (completionWeight objects project) ≤
        total G (completionWeight objects project)
    · exact Nat.le_of_eq (opt.2 G hG h).1
    · omega
  exact ⟨H, hH, Nat.le_trans hg hw⟩

#print axioms optimal_stable
#print axioms erasure_conflict_bichromatic
#print axioms erasure_intersects_of_exchange
#print axioms incidence_targets
#print axioms erase_completion_stage


/-- Two disjoint marked streams may have different row and column budgets.
    With a single integer scale, each stream uses the other stream's budget
    per incidence. No rounding or approximate counts enter the proof. -/
theorem marked_incidence_targets {α β : Type} (sources : List α) (objects : List β)
    (hn : objects.Nodup) (next : α → β → Prop) (sMark : α → Bool) (tMark : β → Bool)
    (off on : Nat) (hoff : 0 < off) (hon : 0 < on)
    (hr : ∀ a ∈ sources, (if sMark a then on else off) ≤ count objects (next a))
    (hc : ∀ b ∈ objects, count sources (fun a => next a b) ≤ (if tMark b then on else off))
    (route : ∀ a ∈ sources, ∀ b ∈ objects, next a b → sMark a = tMark b) :
    ∃ targets : List β, targets.Nodup ∧ sources.length ≤ targets.length ∧
      ∀ b ∈ targets, b ∈ objects ∧ ∃ a ∈ sources, next a b := by
  classical
  let targets := select objects (fun b => ∃ a ∈ sources, next a b)
  let cap := fun s : Bool => if s then on else off
  let other := fun s : Bool => if s then off else on
  let mass := fun a b => indicator (next a b) * other (sMark a)
  have scale (s : Bool) : cap s * other s = off * on := by
    cases s <;> simp [cap, other, Nat.mul_comm]
  refine ⟨targets, nodup_select hn _, ?_, fun _ h => mem_select.mp h⟩
  apply card_le_of_matrix sources targets (off * on) (Nat.mul_pos hoff hon) mass
  · intro a ha
    change off * on ≤ total targets (fun b => indicator (next a b) * other (sMark a))
    rw [total_scale, ← count, ← scale (sMark a)]
    have eqcount : count targets (next a) = count objects (next a) := by
      unfold count targets
      rw [total_select]
      apply total_congr_on
      intro b _
      by_cases h : next a b
      · simp [indicator, h, show ∃ u ∈ sources, next u b from ⟨a, ha, h⟩]
      · simp [indicator, h]
    rw [eqcount]
    exact Nat.mul_le_mul_right _ (hr a ha)
  · intro b hb
    have hbo := (mem_select.mp hb).1
    have hm : total sources (fun a => mass a b) =
        total sources (fun a => indicator (next a b) * other (tMark b)) := by
      apply total_congr_on
      intro a ha
      by_cases hx : next a b
      · simp [mass, route a ha b hbo hx]
      · simp [mass, indicator, hx]
    rw [hm, total_scale, ← count, ← scale (tMark b)]
    exact Nat.mul_le_mul_right _ (hc b hbo)

#print axioms marked_incidence_targets


/-- If deleting a non-singleton trace's label does not decrease its
    completion weight, the target-object premise of erase_completion_stage
    follows by taking every completion of every trimmed heavy trace. -/
theorem erase_completion_of_drop {α β ν : Type} (V : Listing β) (objects : List α)
    (hobjects : objects.Nodup)
    (project : α → β) (has : β → ν → Prop) (src dst : ν) (hne : src ≠ dst)
    (eligible : β → Prop) (move erase : β → β)
    (hE : ∀ A, eligible A ↔ has A src ∧ ¬ has A dst)
    (hmove : ∀ A, eligible A → ∀ v, has (move A) v ↔ v = dst ∨ (v ≠ src ∧ has A v))
    (hinj : ∀ A B, eligible A → eligible B → move A = move B → A = B)
    (herase : ∀ A v, has (erase A) v ↔ v ≠ src ∧ has A v)
    (hdropinj : ∀ A B, has A src → has B src → erase A = erase B → A = B)
    (hmass : ∀ A, eligible A → 0 < completionWeight objects project A →
      completionWeight objects project A ≤ completionWeight objects project (move A))
    (hdrop : ∀ A, has A src → (∃ v, has (erase A) v) →
      0 < completionWeight objects project A →
      completionWeight objects project A ≤ completionWeight objects project (erase A))
    {G : List β}
    (hG : WeightedGood (Related has) (fun _ => True) (completionWeight objects project) G) :
    ∃ H, WeightedGood (Related has) (fun _ => True)
      (completionWeight objects (fun a => erase (project a))) H ∧
      total G (completionWeight objects project) ≤
        total H (completionWeight objects (fun a => erase (project a))) := by
  apply erase_completion_stage V objects project has src dst hne eligible move erase
    hE hmove hinj herase hmass _ hG
  classical
  intro F opt stable s
  dsimp only
  let X := select F (fun A => (∃ B ∈ F, ¬ Related has (erase A) (erase B)) ∧
    labelColour has dst A = s)
  let J := X.map erase
  let T := select objects (fun a => project a ∈ J)
  have hX : X.Nodup := nodup_select opt.1.1 _
  have bad {A : β} (hm : A ∈ X) :
      A ∈ F ∧ ∃ B ∈ F, ¬ Related has (erase A) (erase B) :=
    ⟨(mem_select.mp hm).1, (mem_select.mp hm).2.1⟩
  have source {A : β} (hm : A ∈ X) : has A src := by
    obtain ⟨hA, B, hB, hbad⟩ := bad hm
    exact (erasure_conflict_bichromatic src dst hne opt.1.2.2 (fun A _ => hE A)
      (fun A _ => hmove A) herase stable hA hB hbad).1
  have nonempty {A : β} (hm : A ∈ X) : ∃ v, has (erase A) v := by
    have hA := (bad hm).1
    have hmeet : Related has (erase A) (erase A) := Classical.byContradiction fun hn => by
      have hh := (erasure_conflict_bichromatic src dst hne opt.1.2.2 (fun A _ => hE A)
        (fun A _ => hmove A) herase stable hA hA hn).2.2
      by_cases h : has A dst
      · exact hh.mp h h
      · exact h (hh.mpr h)
    obtain ⟨v,hv,_⟩ := hmeet
    exact ⟨v,hv⟩
  have hJ : J.Nodup := nodup_map_on erase hX
    (fun A hA B hB e => hdropinj A B (source hA) (source hB) e)
  refine ⟨T, nodup_select hobjects _, fun _ ha => (mem_select.mp ha).1, ?_, ?_⟩
  · change (select objects (fun a => project a ∈ X)).length ≤ T.length
    rw [completion_mass V objects project hX,
      show T.length = total J (completionWeight objects project) from completion_mass V objects project hJ]
    unfold J
    rw [total_map]
    exact total_mono fun A hA => hdrop A (source hA) (nonempty hA)
      (opt.1.2.1 A (bad hA).1).2
  · intro a ha
    obtain ⟨A,hAX,he⟩ := List.mem_map.mp (mem_select.mp ha).2
    obtain ⟨_,B,hB,hbad⟩ := bad hAX
    rw [← he]
    refine ⟨fun h => ((herase A src).mp h).1 rfl, A, hAX, fun _ h => h, B, hB, hbad, ?_⟩
    rintro ⟨v,hvA,hvB⟩
    exact hbad ⟨v,hvA,(herase B v).mpr ⟨((herase A v).mp hvA).1,hvB⟩⟩

/-- Each optimization stage transfers any intersecting trace family without
    losing total completion weight. Both projections use one rank universe. -/
def CompletionDominates {α β ν : Type} (objects : List α)
    (has : β → ν → Prop) (old new : α → β) : Prop :=
  ∀ G, WeightedGood (Related has) (fun _ => True) (completionWeight objects old) G →
    ∃ H, WeightedGood (Related has) (fun _ => True) (completionWeight objects new) H ∧
      total G (completionWeight objects old) ≤ total H (completionWeight objects new)

theorem completionDominates_steps {α β ν : Type} (objects : List α) (has : β → ν → Prop)
    (project : Nat → α → β) (n : Nat)
    (step : ∀ i, i < n → CompletionDominates objects has (project i) (project (i + 1))) :
    CompletionDominates objects has (project 0) (project n) := by
  induction n with
  | zero =>
    intro G hG
    exact ⟨G,hG,Nat.le_refl _⟩
  | succ n ih =>
    intro G hG
    obtain ⟨J,hJ,hGJ⟩ := ih (fun i hi => step i (Nat.lt.step hi)) G hG
    obtain ⟨H,hH,hJH⟩ := step n (Nat.lt_succ_self n) J hJ
    exact ⟨H,hH,Nat.le_trans hGJ hJH⟩

/-- The order-independent glue for the geometric stages. An initial
    intersecting image costs no weight, and a final projection containing
    only the indicated leaf has weight at most the actual leaf star. -/
theorem family_le_of_completion_stages {α β ν : Type} (V : Listing β) (objects : List α)
    (has : β → ν → Prop) (project : Nat → α → β) (n : Nat)
    (step : ∀ i, i < n → CompletionDominates objects has (project i) (project (i + 1)))
    (F : List α) (hF : F.Nodup) (valid : ∀ a ∈ F, a ∈ objects)
    (inter : ∀ a ∈ F, ∀ b ∈ F, Related has (project 0 a) (project 0 b))
    (z : ν) (star : α → Prop)
    (last : ∀ a ∈ objects, ∀ v, has (project n a) v ↔ v = z ∧ star a) :
    F.length ≤ count objects star := by
  classical
  let G := select V.items (fun P => ∃ a ∈ F, project 0 a = P)
  have hGn : G.Nodup := nodup_select V.nodup _
  have hG : WeightedGood (Related has) (fun _ => True) (completionWeight objects (project 0)) G := by
    refine ⟨hGn, ?_, ?_⟩
    · intro P hP
      obtain ⟨a,ha,he⟩ := (mem_select.mp hP).2
      have hm : a ∈ select objects (fun a => project 0 a = P) :=
        mem_select.mpr ⟨valid a ha, he⟩
      exact ⟨True.intro, by rw [completionWeight, count_length]; exact List.length_pos_of_mem hm⟩
    · intro P hP Q hQ
      obtain ⟨a,ha,hae⟩ := (mem_select.mp hP).2
      obtain ⟨b,hb,hbe⟩ := (mem_select.mp hQ).2
      simpa only [hae,hbe] using inter a ha b hb
  have hcover (a : α) (ha : a ∈ F) : project 0 a ∈ G :=
    mem_select.mpr ⟨V.full _,a,ha,rfl⟩
  have hstart : F.length ≤ total G (completionWeight objects (project 0)) := by
    have he : (select F (fun a => project 0 a ∈ G)).length = F.length := by
      exact (perm_of_mem_iff (nodup_select hF _) hF (fun a =>
        ⟨fun h => (mem_select.mp h).1, fun h => mem_select.mpr ⟨h,hcover a h⟩⟩)).length_eq
    rw [← he, completion_mass V F (project 0) hGn]
    apply total_mono
    intro P _
    rw [completionWeight, completionWeight, count_length, count_length]
    exact length_le_of_subset (nodup_select hF _) (fun a ha =>
      mem_select.mpr ⟨valid a (mem_select.mp ha).1,(mem_select.mp ha).2⟩)
  obtain ⟨H,hH,hGH⟩ := completionDominates_steps objects has project n step G hG
  refine Nat.le_trans (Nat.le_trans hstart hGH) ?_
  rw [← completion_mass V objects (project n) hH.1, ← count_length]
  unfold count
  apply total_mono
  intro a ha
  by_cases hin : project n a ∈ H
  ·
    obtain ⟨v,hv,_⟩ := hH.2.2 (project n a) hin (project n a) hin
    simp [indicator, hin, ((last a ha v).mp hv).2]
  · simp [indicator, hin]

#print axioms erase_completion_of_drop
#print axioms completionDominates_steps
#print axioms family_le_of_completion_stages

end General.WeightedErasure
