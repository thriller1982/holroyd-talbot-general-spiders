module

/- SPDX-License-Identifier: MIT -/
public import Init

@[expose] public section

namespace General.LeafPolynomial

abbrev Poly := Nat → Int

def sum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => f n + sum f n

theorem sum_congr {f g : Nat → Int} {n : Nat} (h : ∀ i, i < n → f i = g i) :
    sum f n = sum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, h n (Nat.lt_succ_self _), ih (fun i hi => h i (by omega))]

theorem sum_front (f : Nat → Int) (n : Nat) :
    sum f (n+1) = f 0 + sum (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih, sum]
    omega

theorem sum_reverse (f : Nat → Int) (k : Nat) :
    sum (fun i => f (k-i)) (k+1) = sum f (k+1) := by
  induction k generalizing f with
  | zero => simp [sum]
  | succ k ih =>
    have h : sum (fun i => f (k+1-i)) (k+1) = sum (fun j => f (j+1)) (k+1) := by
      rw [← ih (fun j => f (j+1))]
      apply sum_congr
      intro i hi
      have he : k+1-i = k-i+1 := by omega
      exact congrArg f he
    rw [sum, Nat.sub_self, h]
    exact (sum_front f (k+1)).symm

theorem sum_add (a b : Nat → Int) (k : Nat) :
    sum (fun i => a i + b i) k = sum a k + sum b k := by
  induction k with
  | zero => simp [sum]
  | succ k ih => simp only [sum, ih]; omega

theorem sum_sub (a b : Nat → Int) (k : Nat) :
    sum (fun i => a i - b i) k = sum a k - sum b k := by
  induction k with
  | zero => simp [sum]
  | succ k ih => simp only [sum, ih]; omega

theorem sum_nonneg {f : Nat → Int} {k : Nat} (h : ∀ i, i < k → 0 ≤ f i) :
    0 ≤ sum f k := by
  induction k with
  | zero => simp [sum]
  | succ k ih =>
    have h1 := h k (Nat.lt_succ_self _)
    have h2 := ih (fun i hi => h i (by omega))
    rw [sum]
    omega

def one : Poly
  | 0 => 1
  | _ + 1 => 0

def shift (a : Poly) : Poly
  | 0 => 0
  | k + 1 => a k

def plus (a b : Poly) (k : Nat) : Int := a k + b k
def minus (a b : Poly) (k : Nat) : Int := a k - b k

def conv (a b : Poly) (k : Nat) : Int :=
  sum (fun i => a i * b (k-i)) (k+1)

theorem conv_comm (a b : Poly) (k : Nat) : conv a b k = conv b a k := by
  unfold conv
  rw [← sum_reverse (fun i => b i * a (k-i)) k]
  apply sum_congr
  intro i hi
  have he : k - (k-i) = i := by omega
  rw [he, Int.mul_comm]

theorem conv_plus_left (a b c : Poly) (k : Nat) :
    conv (plus a b) c k = conv a c k + conv b c k := by
  simp [conv, plus, Int.add_mul, sum_add]

theorem conv_minus_left (a b c : Poly) (k : Nat) :
    conv (minus a b) c k = conv a c k - conv b c k := by
  simp [conv, minus, Int.sub_mul, sum_sub]

theorem conv_plus_right (a b c : Poly) (k : Nat) :
    conv a (plus b c) k = conv a b k + conv a c k := by
  rw [conv_comm a (plus b c), conv_plus_left, conv_comm b a, conv_comm c a]

theorem conv_minus_right (a b c : Poly) (k : Nat) :
    conv a (minus b c) k = conv a b k - conv a c k := by
  rw [conv_comm a (minus b c), conv_minus_left, conv_comm b a, conv_comm c a]

theorem conv_shift_left (a b : Poly) (k : Nat) :
    conv (shift a) b k = shift (conv a b) k := by
  cases k with
  | zero => simp [conv, sum, shift]
  | succ k =>
    unfold conv
    rw [sum_front]
    simp only [shift, Int.zero_mul, Int.zero_add]
    apply sum_congr
    intro i hi
    have he : k+1-(i+1) = k-i := by omega
    rw [he]

theorem conv_shift_right (a b : Poly) (k : Nat) :
    conv a (shift b) k = shift (conv a b) k := by
  rw [conv_comm a (shift b), conv_shift_left]
  cases k with
  | zero => rfl
  | succ k => exact conv_comm b a k

theorem conv_one (b : Poly) (k : Nat) : conv one b k = b k := by
  unfold conv
  rw [sum_front]
  simp only [one, Nat.sub_zero, Int.one_mul, Int.zero_mul]
  have h : sum (fun _ => (0 : Int)) k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [sum, ih]
  rw [h, Int.add_zero]

theorem conv_nonneg {a b : Poly} {k : Nat} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ conv a b k :=
  sum_nonneg fun i _ => Int.mul_nonneg (ha i) (hb _)

theorem conv_nonpos {a b : Poly} {k : Nat} (ha : ∀ i, a i ≤ 0) (hb : ∀ i, 0 ≤ b i) :
    conv a b k ≤ 0 := by
  have h : 0 ≤ conv (minus (fun _ => 0) a) b k :=
    conv_nonneg (a := minus (fun _ => 0) a) (fun i => by have hi := ha i; change 0 ≤ 0 - a i; omega) hb
  rw [conv_minus_left] at h
  have hz : conv (fun _ => 0) b k = 0 := by
    unfold conv
    have hh : ∀ l, sum (fun _ => (0 : Int)) l = 0 := by
      intro l
      induction l with
      | zero => rfl
      | succ l ih => simp [sum, ih]
    simpa only [Int.zero_mul] using hh (k+1)
  omega

/-- Index zero represents the auxiliary P₋₁; index n+1 represents Pₙ. -/
def path : Nat → Poly
  | 0 => one
  | 1 => one
  | n + 2 => plus (path (n+1)) (shift (path n))

private theorem path_nonneg_pair (n : Nat) :
    (∀ k, 0 ≤ path n k) ∧ (∀ k, 0 ≤ path (n+1) k) := by
  induction n with
  | zero => constructor <;> intro k <;> cases k <;> simp [path, one]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    intro k
    cases k with
    | zero =>
      change 0 ≤ path (n+1) 0 + 0
      simpa only [Int.add_zero] using ih.2 0
    | succ k =>
      change 0 ≤ path (n+1) (k+1) + path n k
      exact Int.add_nonneg (ih.2 _) (ih.1 _)

theorem path_nonneg (n k : Nat) : 0 ≤ path n k :=
  (path_nonneg_pair n).1 k

/-- The off-centre difference for taking the arm of length a+1, rather than length b+1. -/
def determinant (a b : Nat) : Poly :=
  minus (conv (path a) (path (b+1))) (conv (path (a+1)) (path b))

theorem determinant_zero_succ (b k : Nat) :
    determinant 0 (b+1) k = shift (path b) k := by
  change conv one (path (b+2)) k - conv one (path (b+1)) k = _
  rw [conv_one, conv_one]
  change path (b+1) k + shift (path b) k - path (b+1) k = _
  omega

theorem determinant_succ (a b k : Nat) :
    determinant (a+1) (b+1) k = - shift (determinant a b) k := by
  unfold determinant minus
  change conv (path (a+1)) (plus (path (b+1)) (shift (path b))) k
    - conv (plus (path (a+1)) (shift (path a))) (path (b+1)) k
    = - shift (minus (conv (path a) (path (b+1))) (conv (path (a+1)) (path b))) k
  rw [conv_plus_right, conv_plus_left, conv_shift_left, conv_shift_right]
  cases k <;> simp only [shift, minus] <;> omega

theorem determinant_sign {a b : Nat} (hab : a < b) :
    (a % 2 = 0 → ∀ k, 0 ≤ determinant a b k) ∧
      (a % 2 = 1 → ∀ k, determinant a b k ≤ 0) := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      constructor
      · intro _ k
        rw [determinant_zero_succ]
        cases k with
        | zero => simp [shift]
        | succ k => exact path_nonneg _ _
      · omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      obtain ⟨hl, hh⟩ := ih (b := b) (by omega)
      constructor
      · intro ha k
        have hpar : a % 2 = 1 := by omega
        rw [determinant_succ]
        cases k with
        | zero => simp [shift]
        | succ k =>
          have h := hh hpar k
          change 0 ≤ - determinant a b k
          omega
      · intro ha k
        have hpar : a % 2 = 0 := by omega
        rw [determinant_succ]
        cases k with
        | zero => simp [shift]
        | succ k =>
          have h := hl hpar k
          change - determinant a b k ≤ 0
          omega

/-- For distinct arm lengths a+1<b+1 the on-centre local difference, with the
    centre counted, has this form (base case is the forbidden centre). -/
def centreDiff (a b : Nat) : Poly :=
  match a, b with
  | 0, b+1 => fun k => - shift (path b) k
  | a+1, b+1 => shift (determinant a b)
  | _, 0 => fun _ => 0

theorem centreDiff_neg {a b : Nat} (h : a < b) (k : Nat) :
    centreDiff a b k = - determinant a b k := by
  cases b with
  | zero => omega
  | succ b =>
    cases a with
    | zero => simp only [centreDiff, determinant_zero_succ]
    | succ a => simp only [centreDiff, determinant_succ, Int.neg_neg]

/-- Equation (6): after combining both centre states, the sign depends on the
    smaller arm parity and on coefficientwise dominance of the off-state
    polynomials for the other arms. -/
theorem combined_difference {a b : Nat} (hab : a < b) (off on : Poly) (k : Nat) :
    conv (determinant a b) off k + conv (centreDiff a b) on k
      = conv (determinant a b) (minus off on) k := by
  rw [conv_minus_right]
  have h : conv (centreDiff a b) on k = - conv (determinant a b) on k := by
    let zero : Poly := fun _ => 0
    have he : centreDiff a b = minus zero (determinant a b) := by
      funext i
      rw [centreDiff_neg hab]
      simp [minus, zero]
    have hz : conv zero on k = 0 := by
      unfold conv zero
      have hh : ∀ l, sum (fun _ => (0 : Int)) l = 0 := by
        intro l
        induction l with
        | zero => rfl
        | succ l ih => simp [sum, ih]
      simpa only [Int.zero_mul] using hh (k+1)
    rw [he, conv_minus_left, hz, Int.zero_sub]
  omega

theorem combined_sign {a b : Nat} (hab : a < b) {off on : Poly}
    (hdom : ∀ i, on i ≤ off i) (k : Nat) :
    (a % 2 = 0 → 0 ≤ conv (determinant a b) off k + conv (centreDiff a b) on k) ∧
    (a % 2 = 1 → conv (determinant a b) off k + conv (centreDiff a b) on k ≤ 0) := by
  rw [combined_difference hab]
  have hpos : ∀ i, 0 ≤ minus off on i := by
    intro i
    have hh := hdom i
    unfold minus
    omega
  exact ⟨fun h => conv_nonneg ((determinant_sign hab).1 h) hpos,
    fun h => conv_nonpos ((determinant_sign hab).2 h) hpos⟩

/-- Multiplication by a power of x, with zero padding below that degree. -/
def shiftN : Nat → Poly → Poly
  | 0, a => a
  | n+1, a => shift (shiftN n a)

theorem determinant_exact {a b : Nat} (hab : a < b) (k : Nat) :
    determinant a b k = (-1 : Int)^a * shiftN (a+1) (path (b-a-1)) k := by
  induction a generalizing b k with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      rw [determinant_zero_succ]
      simp [shiftN]
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have he : b+1-(a+1)-1 = b-a-1 := by omega
      rw [determinant_succ, he]
      cases k with
      | zero => simp [shiftN, shift]
      | succ k =>
        change -determinant a b k =
          (-1 : Int)^(a+1) * shiftN (a+1) (path (b-a-1)) k
        rw [ih (b := b) (by omega), Int.pow_succ]
        simp [Int.neg_mul, Int.mul_assoc]

theorem path_mono_one (n k : Nat) : path n k ≤ path (n+1) k := by
  cases n with
  | zero => exact Int.le_refl _
  | succ n =>
    change path (n+1) k ≤ path (n+1) k + shift (path n) k
    have h : 0 ≤ shift (path n) k := by
      cases k with
      | zero => simp [shift]
      | succ k => exact path_nonneg n k
    omega

theorem conv_mono_pointwise {a b c d : Poly}
    (ha : ∀ i, 0 ≤ a i) (hd : ∀ i, 0 ≤ d i)
    (hab : ∀ i, a i ≤ b i) (hcd : ∀ i, c i ≤ d i)
    (k : Nat) : conv a c k ≤ conv b d k := by
  have hb : ∀ i, 0 ≤ minus b a i := by
    intro i
    have h := hab i
    unfold minus
    omega
  have hc : ∀ i, 0 ≤ minus d c i := by
    intro i
    have h := hcd i
    unfold minus
    omega
  have h1 := conv_nonneg (k := k) ha hc
  have h2 := conv_nonneg (k := k) hb hd
  rw [conv_minus_right] at h1
  rw [conv_minus_left] at h2
  omega

end General.LeafPolynomial
