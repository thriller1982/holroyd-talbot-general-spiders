module

/- SPDX-License-Identifier: MIT -/
public import General.Theorem

@[expose] public section

namespace General.Palomar

variable {m : Nat} {ell : Fin m → Nat}

/-- The finite list of all indices in ascending order. -/
def indices (n : Nat) : List (Fin n) :=
  Nat.rec (motive := fun n => List (Fin n)) []
    (fun n old => ⟨0, Nat.zero_lt_succ n⟩ :: old.map Fin.succ) n

def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap (fun x => ys.map (fun y => (x, y)))

def functions (xs : List α) (n : Nat) : List (Fin n → α) :=
  Nat.rec (motive := fun n => List (Fin n → α))
    [fun i => Fin.elim0 i]
    (fun n old => (pairs xs old).map (fun p => Fin.cases p.1 p.2)) n

def dependentItems {m : Nat} {β : Fin m → Type}
    (xs : (i : Fin m) → List (β i)) : List ((i : Fin m) → β i) :=
  Nat.rec (motive := fun m => {β : Fin m → Type} →
      ((i : Fin m) → List (β i)) → List ((i : Fin m) → β i))
    (fun {_} _ => [fun i => Fin.elim0 i])
    (fun m rec {β} xs => (pairs (xs 0) (rec (fun i : Fin m => xs i.succ))).map
      (fun p => Fin.cases (motive := β) p.1 p.2)) m xs

def vertices (ell : Fin m → Nat) : List (Vertex ell) :=
  .centre :: (indices m).flatMap (fun i => (indices (ell i)).map (.arm i))

def vertexSets (ell : Fin m → Nat) : List (VertexSet ell) :=
  (pairs [false, true] (dependentItems (fun i => functions [false, true] (ell i)))).map
    (fun p v => match v with | .centre => p.1 | .arm i k => p.2 i k)

def card (A : VertexSet ell) : Nat := ((vertices ell).filter A).length

/-- The non-strict Holroyd–Talbot range, with maximal independent sets of the
actual underlying graph used for the minimum rank threshold. -/
def InRange (ell : Fin m → Nat) (r : Nat) : Prop :=
  1 ≤ r ∧ ∀ A : VertexSet ell, MaximalIndependent A → 2 * r ≤ card A

def RankIndependent (r : Nat) (A : VertexSet ell) : Prop :=
  Independent A ∧ card A = r

noncomputable def indicator (p : Prop) : Nat := by
  classical
  exact if p then 1 else 0

/-- Count a predicate family by evaluating it at each vertex set once. -/
noncomputable def familyCard (F : VertexSet ell → Prop) : Nat :=
  ((vertexSets ell).map (fun A => indicator (F A))).sum

/-- The end of arm i, not a surrogate vertex. -/
def tip (i : Fin m) (h : 0 < ell i) : Vertex ell :=
  .arm i ⟨ell i - 1, Nat.sub_lt h (Nat.zero_lt_succ 0)⟩

noncomputable def starCard (r : Nat) (v : Vertex ell) : Nat :=
  familyCard (fun A => RankIndependent r A ∧ Has A v)

private theorem indices_eq (n : Nat) : indices n = PairSeat.indices n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ⟨0, Nat.zero_lt_succ n⟩ :: (indices n).map Fin.succ = _
    rw [ih]
    rfl

private theorem functions_eq (A : PairSeat.Listing α) (n : Nat) :
    functions A.items n = (A.functions n).items := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pairs A.items (functions A.items n)).map
      (fun p => (Fin.cases p.1 p.2 : Fin (n+1) → α)) = _
    rw [ih]
    rfl

private theorem dependentItems_eq {m : Nat} {β : Fin m → Type}
    (B : (i : Fin m) → PairSeat.Listing (β i)) :
    dependentItems (fun i => (B i).items) = (General.dependentFunctions B).items := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (pairs (B 0).items (dependentItems (fun i : Fin m => (B i.succ).items))).map
      (fun p => (Fin.cases (motive := β) p.1 p.2 : (i : Fin (m+1)) → β i)) = _
    rw [ih]
    rfl

private theorem vertices_eq (ell : Fin m → Nat) : vertices ell = (General.vertices ell).items := by
  simp only [vertices, General.vertices, indices_eq]
  rfl

private theorem sets_eq (ell : Fin m → Nat) : vertexSets ell = (General.vertexSets ell).items := by
  rw [vertexSets]
  change ((pairs PairSeat.Listing.bool.items
    (dependentItems (fun i : Fin m => functions PairSeat.Listing.bool.items (ell i)))).map _) = _
  simp only [functions_eq, dependentItems_eq]
  rfl

private theorem card_eq (A : VertexSet ell) : card A = General.card A := by
  simp only [card, General.card, vertices_eq]

private theorem familyCard_eq (F : VertexSet ell → Prop) : familyCard F = General.familyCard F := by
  simp only [familyCard, General.familyCard, sets_eq, PairSeat.count, PairSeat.total]
  rfl

private theorem range_eq {r : Nat} : InRange ell r ↔ General.InRange ell r := by
  simp only [InRange, General.InRange, card_eq]

private theorem rank_eq {r : Nat} (A : VertexSet ell) : RankIndependent r A ↔ General.RankIndependent r A := by
  simp only [RankIndependent, General.RankIndependent, card_eq]

private theorem tip_eq (i : Fin m) (h : 0 < ell i) : tip i h = General.leaf i h := rfl

private theorem starCard_eq (r : Nat) (v : Vertex ell) :
    starCard r v = (General.vertexStar r v).items.length := by
  rw [starCard, familyCard_eq, ← General.vertexStar_card]
  congr 1
  funext A
  exact propext (and_congr (rank_eq A) Iff.rfl)

/-- For every positive number of positive arm lengths, any intersecting
family of independent sets of rank 1 ≤ r ≤ ⌊μ/2⌋ has cardinality at most
the star at the preferred leaf. Here μ is the minimum size of a maximal
independent set. No restriction that arms have equal lengths is imposed. -/
theorem graph_holroydTalbot {r : Nat} (hm : 0 < m) (hl : ∀ i, 0 < ell i)
    (range : InRange ell r) {i : Fin m} (hi : PreferredArm ell i)
    {F : VertexSet ell → Prop} (hRank : ∀ A, F A → RankIndependent r A)
    (hMeet : Intersecting F) : familyCard F ≤ starCard r (tip i (hl i)) := by
  rw [familyCard_eq, starCard_eq, tip_eq]
  exact General.graph_holroydTalbot hm hl (range_eq.mp range) hi
    (fun A hA => (rank_eq A).mp (hRank A hA)) hMeet

#print axioms graph_holroydTalbot

end General.Palomar

