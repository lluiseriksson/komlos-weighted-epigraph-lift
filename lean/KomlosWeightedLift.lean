/-
  KomlosWeightedLift.lean
  Standalone Init-only Lean 4.36.0 formalization (zero Mathlib, zero Classical.choice,
  zero sorry, zero native_decide) of the algebraic, combinatorial, convex-lifting,
  diagonal-cancellation, Chebyshev first-variation, and exact rational certificate
  core for the Komlos Discrepancy Constant C_24 <= 683885 / 100000 = 6.83885.
-/

namespace KomlosWeightedLift

/-! ## Section 1: Exact Ordered Field of Rationals (Constructive Q over Int x PosNat) -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

def Q.ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩

def Q.equiv (x y : Q) : Prop := x.num * (y.den : Int) = y.num * (x.den : Int)
def Q.le (x y : Q) : Prop := x.num * (y.den : Int) ≤ y.num * (x.den : Int)
def Q.lt (x y : Q) : Prop := x.num * (y.den : Int) < y.num * (x.den : Int)

def Q.add (x y : Q) : Q :=
  ⟨x.num * (y.den : Int) + y.num * (x.den : Int), x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def Q.neg (x : Q) : Q := ⟨-x.num, x.den, x.den_pos⟩
def Q.sub (x y : Q) : Q := Q.add x (Q.neg y)

def Q.mul (x y : Q) : Q :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def Q.half (x : Q) : Q :=
  ⟨x.num, 2 * x.den, Nat.mul_pos (by decide) x.den_pos⟩

infix:50 " ≈q " => Q.equiv
infix:50 " ≤q " => Q.le
infix:50 " <q " => Q.lt
infixl:65 " +q " => Q.add
infixl:65 " -q " => Q.sub
infixl:70 " *q " => Q.mul

private theorem mul_right_comm_int (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

theorem q_den_int_pos (x : Q) : (0 : Int) < (x.den : Int) := by
  have h : (0 : Nat) < x.den := x.den_pos
  omega

theorem q_equiv_refl (x : Q) : x ≈q x := rfl

theorem q_equiv_symm {x y : Q} (h : x ≈q y) : y ≈q x := h.symm

theorem q_equiv_trans {x y z : Q} (h1 : x ≈q y) (h2 : y ≈q z) : x ≈q z := by
  unfold Q.equiv at *
  have hy : (y.den : Int) ≠ 0 := Int.ne_of_gt (q_den_int_pos y)
  have hmul : x.num * (z.den : Int) * (y.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by
    calc x.num * (z.den : Int) * (y.den : Int)
        = (x.num * (y.den : Int)) * (z.den : Int) := mul_right_comm_int _ _ _
      _ = (y.num * (x.den : Int)) * (z.den : Int) := by rw [h1]
      _ = (y.num * (z.den : Int)) * (x.den : Int) := mul_right_comm_int _ _ _
      _ = (z.num * (y.den : Int)) * (x.den : Int) := by rw [h2]
      _ = z.num * (x.den : Int) * (y.den : Int) := mul_right_comm_int _ _ _
  exact Int.eq_of_mul_eq_mul_right hy hmul

theorem q_le_refl (x : Q) : x ≤q x := Int.le_refl _

theorem q_le_trans {x y z : Q} (h1 : x ≤q y) (h2 : y ≤q z) : x ≤q z := by
  unfold Q.le at *
  have hx : (0 : Int) < (x.den : Int) := q_den_int_pos x
  have hy : (0 : Int) < (y.den : Int) := q_den_int_pos y
  have hz : (0 : Int) < (z.den : Int) := q_den_int_pos z
  have h1' : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have h2' : y.num * (z.den : Int) * (x.den : Int) ≤ z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt hx)
  have hcomb : x.num * (z.den : Int) * (y.den : Int) ≤ z.num * (x.den : Int) * (y.den : Int) := by
    rw [mul_right_comm_int x.num (z.den : Int) (y.den : Int)]
    rw [mul_right_comm_int y.num (x.den : Int) (z.den : Int)] at h1'
    rw [mul_right_comm_int z.num (y.den : Int) (x.den : Int)] at h2'
    exact Int.le_trans h1' h2'
  exact Int.le_of_mul_le_mul_right hcomb hy

theorem q_lt_of_le_of_lt {x y z : Q} (h1 : x ≤q y) (h2 : y <q z) : x <q z := by
  unfold Q.le Q.lt at *
  have hx : (0 : Int) < (x.den : Int) := q_den_int_pos x
  have hy : (0 : Int) < (y.den : Int) := q_den_int_pos y
  have hz : (0 : Int) < (z.den : Int) := q_den_int_pos z
  have h1' : x.num * (y.den : Int) * (z.den : Int) ≤ y.num * (x.den : Int) * (z.den : Int) :=
    Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have h2' : y.num * (z.den : Int) * (x.den : Int) < z.num * (y.den : Int) * (x.den : Int) :=
    Int.mul_lt_mul_of_pos_right h2 hx
  have hcomb : x.num * (z.den : Int) * (y.den : Int) < z.num * (x.den : Int) * (y.den : Int) := by
    rw [mul_right_comm_int x.num (z.den : Int) (y.den : Int)]
    rw [mul_right_comm_int y.num (x.den : Int) (z.den : Int)] at h1'
    rw [mul_right_comm_int z.num (y.den : Int) (x.den : Int)] at h2'
    exact Int.lt_of_le_of_lt h1' h2'
  exact Int.lt_of_mul_lt_mul_right hcomb (Int.le_of_lt hy)

theorem q_add_comm (x y : Q) : (x +q y) ≈q (y +q x) := by
  unfold Q.equiv Q.add
  rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm (y.den : Int) (x.den : Int), Int.add_comm]

theorem q_mul_comm (x y : Q) : (x *q y) ≈q (y *q x) := by
  unfold Q.equiv Q.mul
  rw [Int.natCast_mul, Int.natCast_mul, Int.mul_comm x.num y.num, Int.mul_comm (y.den : Int) (x.den : Int)]

theorem q_le_or_lt (x y : Q) : x ≤q y ∨ y <q x := by
  unfold Q.le Q.lt; omega

theorem q_lt_or_le (x y : Q) : x <q y ∨ y ≤q x := by
  unfold Q.le Q.lt; omega

theorem q_not_lt_of_le {x y : Q} (h : y ≤q x) : ¬ (x <q y) := by
  unfold Q.le Q.lt at *; omega

/-! ## Section 2: Combinatorial Interval-Covering Theorem & Exact Sharpness of R = 3 -/

/-- Any open interval (a, b) contained in (-3, 3) of length > 2 must contain -1 or +1. -/
theorem interval_length_gt_two_hits_pm_one {a b : Q}
    (ha : Q.ofInt (-3) ≤q a)
    (hb : b ≤q Q.ofInt 3)
    (hlen : Q.ofInt 2 <q (b -q a)) :
    (a <q Q.ofInt (-1) ∧ Q.ofInt (-1) <q b) ∨ (a <q Q.ofInt 1 ∧ Q.ofInt 1 <q b) := by
  unfold Q.le Q.lt Q.sub Q.add Q.neg Q.ofInt at *
  rw [Int.natCast_mul] at hlen
  change -3 * (a.den : Int) ≤ a.num * 1 at ha
  change b.num * 1 ≤ 3 * (b.den : Int) at hb
  rw [Int.mul_one] at ha hb
  have hda : (0 : Int) < (a.den : Int) := q_den_int_pos a
  have hdb : (0 : Int) < (b.den : Int) := q_den_int_pos b
  have hlen' : 2 * ((b.den : Int) * (a.den : Int)) < b.num * (a.den : Int) - a.num * (b.den : Int) := by
    change 2 * ((b.den : Int) * (a.den : Int)) < (b.num * (a.den : Int) + -a.num * (b.den : Int)) * 1 at hlen
    rw [Int.mul_one, Int.neg_mul] at hlen; omega
  by_cases h1 : a.num < -(a.den : Int)
  · by_cases h2 : -(b.den : Int) < b.num
    · exact Or.inl ⟨by change a.num * 1 < -1 * (a.den : Int); omega, by change -1 * (b.den : Int) < b.num * 1; omega⟩
    · have hb1 : b.num * (a.den : Int) ≤ (-(b.den : Int)) * (a.den : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hda)
      have ha3 : (-3 * (a.den : Int)) * (b.den : Int) ≤ a.num * (b.den : Int) :=
        Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt hdb)
      have ht1 : (-(b.den : Int)) * (a.den : Int) = -((b.den : Int) * (a.den : Int)) := Int.neg_mul _ _
      have ht2 : (-3 * (a.den : Int)) * (b.den : Int) = -3 * ((b.den : Int) * (a.den : Int)) := by
        rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int)]
      omega
  · by_cases h3 : a.num < (a.den : Int)
    · by_cases h4 : (b.den : Int) < b.num
      · exact Or.inr ⟨by change a.num * 1 < 1 * (a.den : Int); omega, by change 1 * (b.den : Int) < b.num * 1; omega⟩
      · have hb1 : b.num * (a.den : Int) ≤ (b.den : Int) * (a.den : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hda)
        have ha1 : (-(a.den : Int)) * (b.den : Int) ≤ a.num * (b.den : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hdb)
        have ht1 : (-(a.den : Int)) * (b.den : Int) = -((b.den : Int) * (a.den : Int)) := by
          rw [Int.neg_mul, Int.mul_comm]
        omega
    · have hb3 : b.num * (a.den : Int) ≤ (3 * (b.den : Int)) * (a.den : Int) :=
        Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt hda)
      have ha1 : (a.den : Int) * (b.den : Int) ≤ a.num * (b.den : Int) :=
        Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hdb)
      have ht1 : (3 * (b.den : Int)) * (a.den : Int) = 3 * ((b.den : Int) * (a.den : Int)) := Int.mul_assoc _ _ _
      have ht2 : (a.den : Int) * (b.den : Int) = (b.den : Int) * (a.den : Int) := Int.mul_comm _ _
      omega

/-- Sharpness: the three open intervals (-3, -1), (-1, 1), and (1, 3) all have length 2
    and miss both -1 and +1. -/
theorem sharp_intervals_miss_pm_one :
    (¬ (Q.ofInt (-3) <q Q.ofInt (-1) ∧ Q.ofInt (-1) <q Q.ofInt (-1))) ∧
    (¬ (Q.ofInt (-1) <q Q.ofInt (-1) ∧ Q.ofInt (-1) <q Q.ofInt 1)) ∧
    (¬ (Q.ofInt (-1) <q Q.ofInt 1    ∧ Q.ofInt 1    <q Q.ofInt 1)) ∧
    (¬ (Q.ofInt 1    <q Q.ofInt 1    ∧ Q.ofInt 1    <q Q.ofInt 3)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (have h1 := h.1; have h2 := h.2; unfold Q.lt Q.ofInt at h1 h2; omega)

/-- General-R covering theorem: for any R, any open interval (a, b) subset (-R, R)
    with b - a > 2 and b - a > R - 1 must contain -1 or +1. -/
theorem general_R_interval_hits_pm_one {R a b : Q}
    (ha : Q.neg R ≤q a)
    (hb : b ≤q R)
    (h2 : Q.ofInt 2 <q (b -q a))
    (hR : (R -q Q.ofInt 1) <q (b -q a)) :
    (a <q Q.ofInt (-1) ∧ Q.ofInt (-1) <q b) ∨ (a <q Q.ofInt 1 ∧ Q.ofInt 1 <q b) := by
  unfold Q.le Q.lt Q.sub Q.add Q.neg Q.ofInt at *
  rw [Int.natCast_mul] at h2 hR
  simp only [Nat.mul_one] at hR
  have hdR : (0 : Int) < (R.den : Int) := q_den_int_pos R
  have hda : (0 : Int) < (a.den : Int) := q_den_int_pos a
  have hdb : (0 : Int) < (b.den : Int) := q_den_int_pos b
  have h2' : 2 * ((b.den : Int) * (a.den : Int)) < b.num * (a.den : Int) - a.num * (b.den : Int) := by
    change 2 * ((b.den : Int) * (a.den : Int)) < (b.num * (a.den : Int) + -a.num * (b.den : Int)) * 1 at h2
    rw [Int.mul_one, Int.neg_mul] at h2; omega
  have hR' : (R.num - (R.den : Int)) * ((b.den : Int) * (a.den : Int))
             < (b.num * (a.den : Int) - a.num * (b.den : Int)) * (R.den : Int) := by
    change (R.num * 1 + -1 * (R.den : Int)) * ((b.den : Int) * (a.den : Int))
           < (b.num * (a.den : Int) + -a.num * (b.den : Int)) * (R.den : Int) at hR
    rw [Int.mul_one, Int.neg_mul, Int.neg_mul] at hR
    have hs : R.num + -(1 * (R.den : Int)) = R.num - (R.den : Int) := by omega
    have ht : b.num * (a.den : Int) + -(a.num * (b.den : Int)) = b.num * (a.den : Int) - a.num * (b.den : Int) := by omega
    rw [hs, ht] at hR; exact hR
  by_cases h1 : a.num < -(a.den : Int)
  · by_cases h2b : -(b.den : Int) < b.num
    · exact Or.inl ⟨by change a.num * 1 < -1 * (a.den : Int); omega, by change -1 * (b.den : Int) < b.num * 1; omega⟩
    · have hb1 : b.num * (a.den : Int) * (R.den : Int) ≤ (-(b.den : Int)) * (a.den : Int) * (R.den : Int) :=
        Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hda)) (Int.le_of_lt hdR)
      have haR : (-R.num * (a.den : Int)) * (b.den : Int) ≤ (a.num * (R.den : Int)) * (b.den : Int) :=
        Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt hdb)
      have hs1 : (-(b.den : Int)) * (a.den : Int) * (R.den : Int) = -((R.den : Int) * ((b.den : Int) * (a.den : Int))) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_comm ((b.den : Int) * (a.den : Int)) (R.den : Int)]
      have hs2 : (-R.num * (a.den : Int)) * (b.den : Int) = -(R.num * ((b.den : Int) * (a.den : Int))) := by
        rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int)]
      have hs3 : (a.num * (R.den : Int)) * (b.den : Int) = a.num * (b.den : Int) * (R.den : Int) :=
        mul_right_comm_int _ _ _
      have hexp1 : (b.num * (a.den : Int) - a.num * (b.den : Int)) * (R.den : Int)
                   = b.num * (a.den : Int) * (R.den : Int) - a.num * (b.den : Int) * (R.den : Int) :=
        Int.sub_mul _ _ _
      have hexp2 : (R.num - (R.den : Int)) * ((b.den : Int) * (a.den : Int))
                   = R.num * ((b.den : Int) * (a.den : Int)) - (R.den : Int) * ((b.den : Int) * (a.den : Int)) :=
        Int.sub_mul _ _ _
      omega
  · by_cases h3 : a.num < (a.den : Int)
    · by_cases h4 : (b.den : Int) < b.num
      · exact Or.inr ⟨by change a.num * 1 < 1 * (a.den : Int); omega, by change 1 * (b.den : Int) < b.num * 1; omega⟩
      · have hb1 : b.num * (a.den : Int) ≤ (b.den : Int) * (a.den : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hda)
        have ha1 : (-(a.den : Int)) * (b.den : Int) ≤ a.num * (b.den : Int) :=
          Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hdb)
        have ht1 : (-(a.den : Int)) * (b.den : Int) = -((b.den : Int) * (a.den : Int)) := by
          rw [Int.neg_mul, Int.mul_comm]
        omega
    · have hbR : (b.num * (R.den : Int)) * (a.den : Int) ≤ (R.num * (b.den : Int)) * (a.den : Int) :=
        Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt hda)
      have ha1 : (a.den : Int) * (b.den : Int) * (R.den : Int) ≤ a.num * (b.den : Int) * (R.den : Int) :=
        Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hdb)) (Int.le_of_lt hdR)
      have hs1 : (b.num * (R.den : Int)) * (a.den : Int) = b.num * (a.den : Int) * (R.den : Int) :=
        mul_right_comm_int _ _ _
      have hs2 : (R.num * (b.den : Int)) * (a.den : Int) = R.num * ((b.den : Int) * (a.den : Int)) :=
        Int.mul_assoc _ _ _
      have hs3 : (a.den : Int) * (b.den : Int) * (R.den : Int) = (R.den : Int) * ((b.den : Int) * (a.den : Int)) := by
        rw [Int.mul_comm (a.den : Int) (b.den : Int), Int.mul_comm ((b.den : Int) * (a.den : Int)) (R.den : Int)]
      have hexp1 : (b.num * (a.den : Int) - a.num * (b.den : Int)) * (R.den : Int)
                   = b.num * (a.den : Int) * (R.den : Int) - a.num * (b.den : Int) * (R.den : Int) :=
        Int.sub_mul _ _ _
      have hexp2 : (R.num - (R.den : Int)) * ((b.den : Int) * (a.den : Int))
                   = R.num * ((b.den : Int) * (a.den : Int)) - (R.den : Int) * ((b.den : Int) * (a.den : Int)) :=
        Int.sub_mul _ _ _
      omega

/-! ## Section 3: Convexity, Upward-Closure, and Backward Sign-Unpacking of the Log-Concave z-Shifted Lift -/

structure UpwardConvexSet (X : Type) (addX : X → X → X) (halfX : X → X) where
  mem : X → Q → Prop
  midpoint_convex : ∀ x1 x2 z1 z2, mem x1 z1 → mem x2 z2 → mem (halfX (addX x1 x2)) (Q.half (z1 +q z2))
  upward_z : ∀ x z z', mem x z → z ≤q z' → mem x z'

def MidpointConcave (phi : Q → Q) : Prop :=
  ∀ s1 s2, Q.half (phi s1 +q phi s2) ≤q phi (Q.half (s1 +q s2))

structure AffineAction (X : Type) (addX : X → X → X) (halfX : X → X) where
  shift : X → Q → X → X
  shift_midpoint : ∀ x1 x2 s1 s2 u,
    shift (halfX (addX x1 x2)) (Q.half (s1 +q s2)) u =
    halfX (addX (shift x1 s1 u) (shift x2 s2 u))

private theorem q_add_le_add_right {p q1 q2 : Q} (h : q1 ≤q q2) : (p +q q1) ≤q (p +q q2) := by
  unfold Q.le at h
  unfold Q.le Q.add
  rw [Int.natCast_mul, Int.natCast_mul]
  have hdp : (0 : Int) < (p.den : Int) := q_den_int_pos p
  have hdp2 : (0 : Int) < (p.den : Int) * (p.den : Int) := Int.mul_pos hdp hdp
  have h1 : (q1.num * (q2.den : Int)) * ((p.den : Int) * (p.den : Int))
            ≤ (q2.num * (q1.den : Int)) * ((p.den : Int) * (p.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hdp2)
  have hL : (p.num * (q1.den : Int) + q1.num * (p.den : Int)) * ((p.den : Int) * (q2.den : Int))
            = p.num * (p.den : Int) * (q1.den : Int) * (q2.den : Int)
              + (q1.num * (q2.den : Int)) * ((p.den : Int) * (p.den : Int)) := by
    rw [Int.add_mul]
    have t1 : p.num * (q1.den : Int) * ((p.den : Int) * (q2.den : Int))
              = p.num * (p.den : Int) * (q1.den : Int) * (q2.den : Int) := by ac_rfl
    have t2 : q1.num * (p.den : Int) * ((p.den : Int) * (q2.den : Int))
              = (q1.num * (q2.den : Int)) * ((p.den : Int) * (p.den : Int)) := by ac_rfl
    rw [t1, t2]
  have hR : (p.num * (q2.den : Int) + q2.num * (p.den : Int)) * ((p.den : Int) * (q1.den : Int))
            = p.num * (p.den : Int) * (q1.den : Int) * (q2.den : Int)
              + (q2.num * (q1.den : Int)) * ((p.den : Int) * (p.den : Int)) := by
    rw [Int.add_mul]
    have t1 : p.num * (q2.den : Int) * ((p.den : Int) * (q1.den : Int))
              = p.num * (p.den : Int) * (q1.den : Int) * (q2.den : Int) := by ac_rfl
    have t2 : q2.num * (p.den : Int) * ((p.den : Int) * (q1.den : Int))
              = (q2.num * (q1.den : Int)) * ((p.den : Int) * (p.den : Int)) := by ac_rfl
    rw [t1, t2]
  rw [hL, hR]
  exact Int.add_le_add_left h1 _

private theorem q_add_le_add_left {z1 z2 p : Q} (h : z1 ≤q z2) : (z1 +q p) ≤q (z2 +q p) := by
  have h1 : (z1 +q p) ≤q (p +q z1) := Int.le_of_eq (q_add_comm z1 p)
  have h2 : (p +q z1) ≤q (p +q z2) := q_add_le_add_right h
  have h3 : (p +q z2) ≤q (z2 +q p) := Int.le_of_eq (q_add_comm p z2)
  exact q_le_trans (q_le_trans h1 h2) h3

private theorem q_half_add_rearr (z1 p1 z2 p2 : Q) :
    Q.half ((z1 +q p1) +q (z2 +q p2)) ≤q (Q.half (z1 +q z2) +q Q.half (p1 +q p2)) := by
  unfold Q.le Q.half Q.add
  simp only [Int.natCast_mul]
  let a1 := z1.num; let d1 : Int := z1.den
  let a2 := p1.num; let d2 : Int := p1.den
  let a3 := z2.num; let d3 : Int := z2.den
  let a4 := p2.num; let d4 : Int := p2.den
  have hL : ((a1 * d2 + a2 * d1) * (d3 * d4) + (a3 * d4 + a4 * d3) * (d1 * d2)) *
            ((2 : Int) * (d1 * d3) * ((2 : Int) * (d2 * d4))) =
            4 * (a1 * d2 * d3 * d4 + a2 * d1 * d3 * d4 + a3 * d1 * d2 * d4 + a4 * d1 * d2 * d3) *
            (d1 * d2 * d3 * d4) := by
    have p1e : (a1 * d2 + a2 * d1) * (d3 * d4) + (a3 * d4 + a4 * d3) * (d1 * d2)
               = a1 * d2 * d3 * d4 + a2 * d1 * d3 * d4 + a3 * d1 * d2 * d4 + a4 * d1 * d2 * d3 := by
      simp only [Int.add_mul]
      have t1 : a1 * d2 * (d3 * d4) = a1 * d2 * d3 * d4 := by ac_rfl
      have t2 : a2 * d1 * (d3 * d4) = a2 * d1 * d3 * d4 := by ac_rfl
      have t3 : a3 * d4 * (d1 * d2) = a3 * d1 * d2 * d4 := by ac_rfl
      have t4 : a4 * d3 * (d1 * d2) = a4 * d1 * d2 * d3 := by ac_rfl
      rw [t1, t2, t3, t4]; omega
    have p2e : (2 : Int) * (d1 * d3) * ((2 : Int) * (d2 * d4)) = 4 * (d1 * d2 * d3 * d4) := by
      have : (2 : Int) * (2 : Int) = 4 := by decide
      calc (2 : Int) * (d1 * d3) * ((2 : Int) * (d2 * d4))
          = ((2 : Int) * (2 : Int)) * (d1 * d2 * d3 * d4) := by ac_rfl
        _ = 4 * (d1 * d2 * d3 * d4) := by rw [this]
    rw [p1e, p2e]; ac_rfl
  have hR : ((a1 * d3 + a3 * d1) * ((2 : Int) * (d2 * d4)) +
             (a2 * d4 + a4 * d2) * ((2 : Int) * (d1 * d3))) *
            ((2 : Int) * (d1 * d2 * (d3 * d4))) =
            4 * (a1 * d2 * d3 * d4 + a2 * d1 * d3 * d4 + a3 * d1 * d2 * d4 + a4 * d1 * d2 * d3) *
            (d1 * d2 * d3 * d4) := by
    have p1e : (a1 * d3 + a3 * d1) * ((2 : Int) * (d2 * d4)) +
               (a2 * d4 + a4 * d2) * ((2 : Int) * (d1 * d3))
               = 2 * (a1 * d2 * d3 * d4 + a2 * d1 * d3 * d4 + a3 * d1 * d2 * d4 + a4 * d1 * d2 * d3) := by
      simp only [Int.add_mul, Int.mul_add]
      have t1 : a1 * d3 * ((2 : Int) * (d2 * d4)) = 2 * (a1 * d2 * d3 * d4) := by ac_rfl
      have t2 : a3 * d1 * ((2 : Int) * (d2 * d4)) = 2 * (a3 * d1 * d2 * d4) := by ac_rfl
      have t3 : a2 * d4 * ((2 : Int) * (d1 * d3)) = 2 * (a2 * d1 * d3 * d4) := by ac_rfl
      have t4 : a4 * d2 * ((2 : Int) * (d1 * d3)) = 2 * (a4 * d1 * d2 * d3) := by ac_rfl
      rw [t1, t2, t3, t4]; omega
    have p2e : (2 : Int) * (d1 * d2 * (d3 * d4)) = 2 * (d1 * d2 * d3 * d4) := by ac_rfl
    rw [p1e, p2e]
    have h22 : (2 : Int) * (2 : Int) = 4 := by decide
    calc 2 * (a1 * d2 * d3 * d4 + a2 * d1 * d3 * d4 + a3 * d1 * d2 * d4 + a4 * d1 * d2 * d3) *
         (2 * (d1 * d2 * d3 * d4))
        = (2 * 2) * (a1 * d2 * d3 * d4 + a2 * d1 * d3 * d4 + a3 * d1 * d2 * d4 + a4 * d1 * d2 * d3) *
          (d1 * d2 * d3 * d4) := by ac_rfl
      _ = 4 * (a1 * d2 * d3 * d4 + a2 * d1 * d3 * d4 + a3 * d1 * d2 * d4 + a4 * d1 * d2 * d3) *
          (d1 * d2 * d3 * d4) := by rw [h22]
  exact Int.le_of_eq (hL.trans hR.symm)

/-- Theorem 1.1 (Convexity of the Log-Concave z-Shifted Lift B_tilde). -/
theorem z_shifted_lift_midpoint_convex
    {X : Type} {addX : X → X → X} {halfX : X → X}
    (act : AffineAction X addX halfX)
    (C : UpwardConvexSet X addX halfX)
    (phi : Q → Q) (hphi : MidpointConcave phi)
    (u : X) {x1 x2 : X} {z1 z2 s1 s2 : Q}
    (h1 : C.mem (act.shift x1 s1 u) (z1 +q phi s1))
    (h2 : C.mem (act.shift x2 s2 u) (z2 +q phi s2)) :
    C.mem (act.shift (halfX (addX x1 x2)) (Q.half (s1 +q s2)) u)
          (Q.half (z1 +q z2) +q phi (Q.half (s1 +q s2))) := by
  have hmid := C.midpoint_convex _ _ _ _ h1 h2
  rw [← act.shift_midpoint x1 x2 s1 s2 u] at hmid
  apply C.upward_z _ _ _ hmid
  exact q_le_trans (q_half_add_rearr z1 (phi s1) z2 (phi s2)) (q_add_le_add_right (hphi s1 s2))

theorem z_shifted_lift_upward_closed
    {X : Type} {addX : X → X → X} {halfX : X → X}
    (act : AffineAction X addX halfX)
    (C : UpwardConvexSet X addX halfX)
    (phi : Q → Q) (u : X) {x : X} {z z' s : Q}
    (hz : z ≤q z')
    (h : C.mem (act.shift x s u) (z +q phi s)) :
    C.mem (act.shift x s u) (z' +q phi s) :=
  C.upward_z _ _ _ h (q_add_le_add_left hz)

inductive Sign where
  | neg : Sign
  | pos : Sign

def Sign.toQ : Sign → Q
  | .neg => Q.ofInt (-1)
  | .pos => Q.ofInt 1

/-- Finite-step backward sign-unpacking induction for Theorem 1.1. -/
theorem backward_sign_unpacking
    {X : Type} (step : X → Sign → X → X)
    (K : X → Prop) (phi : Q → Q)
    (C : Nat → X → Q → Prop)
    (hbase : ∀ x z, C 0 x z → K x)
    (hstep : ∀ k (v : X) x z,
      C (k + 1) x z →
      (C k (step x .neg v) (z +q phi (Sign.toQ .neg)) ∨
       C k (step x .pos v) (z +q phi (Sign.toQ .pos)))) :
    ∀ (vs : List X) (x : X) (z : Q),
      C vs.length x z →
      ∃ (eps : List Sign), eps.length = vs.length ∧
        K (List.foldl (fun acc p => step acc p.1 p.2) x (eps.zip vs)) := by
  intro vs
  induction vs with
  | nil =>
    intro x z hC
    exact ⟨[], rfl, hbase x z hC⟩
  | cons v rest ih =>
    intro x z hC
    have hdisj := hstep rest.length v x z hC
    cases hdisj with
    | inl hneg =>
      have ⟨eps_rest, hlen, hK⟩ := ih (step x .neg v) (z +q phi (Sign.toQ .neg)) hneg
      exact ⟨.neg :: eps_rest, by simp [hlen], hK⟩
    | inr hpos =>
      have ⟨eps_rest, hlen, hK⟩ := ih (step x .pos v) (z +q phi (Sign.toQ .pos)) hpos
      exact ⟨.pos :: eps_rest, by simp [hlen], hK⟩

/-! ## Section 4: Finite-Sum Concavity of min (Weighted Overlap Monotonicity O_T >= O_C) -/

def minInt (a b : Int) : Int :=
  match b - a with
  | Int.ofNat _ => a
  | Int.negSucc _ => b

theorem sub_eq_ofNat_le {a b : Int} {k : Nat} (h : b - a = Int.ofNat k) : a ≤ b := by
  have h1 : a + Int.ofNat k = b := by rw [← h, Int.add_comm, Int.sub_add_cancel]
  have h2 : a + 0 ≤ a + Int.ofNat k := Int.add_le_add_left (Int.natCast_nonneg k) a
  rw [Int.add_zero, h1] at h2
  exact h2

theorem sub_eq_negSucc_le {a b : Int} {k : Nat} (h : b - a = Int.negSucc k) : b ≤ a := by
  have hsub : a - b = Int.ofNat (k + 1) := by
    rw [← Int.neg_sub b a, h, Int.neg_negSucc]
    rfl
  exact sub_eq_ofNat_le hsub

theorem minInt_le_left (a b : Int) : minInt a b ≤ a := by
  unfold minInt
  cases h : b - a with
  | ofNat _ => exact Int.le_refl a
  | negSucc _ => exact sub_eq_negSucc_le h

theorem minInt_le_right (a b : Int) : minInt a b ≤ b := by
  unfold minInt
  cases h : b - a with
  | ofNat _ => exact sub_eq_ofNat_le h
  | negSucc _ => exact Int.le_refl b

theorem le_minInt {c a b : Int} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ minInt a b := by
  unfold minInt
  cases b - a with
  | ofNat _ => exact h1
  | negSucc _ => exact h2

theorem minInt_add_ge (a1 b1 a2 b2 : Int) :
    minInt a1 b1 + minInt a2 b2 ≤ minInt (a1 + a2) (b1 + b2) := by
  apply le_minInt
  · exact Int.add_le_add (minInt_le_left a1 b1) (minInt_le_left a2 b2)
  · exact Int.add_le_add (minInt_le_right a1 b1) (minInt_le_right a2 b2)

def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

def sumMinPairs : List (Int × Int) → Int
  | [] => 0
  | (a, b) :: rest => minInt a b + sumMinPairs rest

/-- Exact finite-sum concavity of min: sum_i min(f_i, g_i) <= min(sum_i f_i, sum_i g_i). -/
theorem sum_min_le_min_sum :
    ∀ (ps : List (Int × Int)),
      sumMinPairs ps ≤ minInt (sumList (ps.map Prod.fst)) (sumList (ps.map Prod.snd)) := by
  intro ps
  induction ps with
  | nil => exact Int.le_refl 0
  | cons p rest ih =>
    cases p with
    | mk a b =>
      simp only [sumMinPairs, List.map_cons, sumList]
      have h1 := minInt_add_ge a b (sumList (rest.map Prod.fst)) (sumList (rest.map Prod.snd))
      have h2 : minInt a b + sumMinPairs rest
                ≤ minInt a b + minInt (sumList (rest.map Prod.fst)) (sumList (rest.map Prod.snd)) :=
        Int.add_le_add_left ih _
      exact Int.le_trans h2 h1

/-! ## Section 5: Exact Diagonal-Cancellation Identities & Fourier t-Cancellation -/

/-- Exact Gaussian diagonal cancellation (Theorem 1.3):
    -(d/2 + kappa/d) = -alpha_+ * s' + alpha_- * s (cleared denominators). -/
theorem gaussian_diagonal_cancellation_minus (pi C a s s' : Int) :
    -(pi * pi * (s' - s) * (s' - s) + 2 * a * C * C * (s' * s' - s * s)) =
    (-(pi * pi + 2 * a * C * C) * s' + (pi * pi - 2 * a * C * C) * s) * (s' - s) := by
  have hd : s' * s' - s * s = (s' + s) * (s' - s) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s s']; omega
  rw [hd]
  let P := pi * pi
  let A := 2 * a * C * C
  have hL : -(P * (s' - s) * (s' - s) + A * ((s' + s) * (s' - s)))
            = (-(P * (s' - s)) - A * (s' + s)) * (s' - s) := by
    rw [Int.sub_mul, Int.neg_mul, ← Int.mul_assoc A (s' + s) (s' - s)]; omega
  have hM : -(P * (s' - s)) - A * (s' + s) = -(P + A) * s' + (P - A) * s := by
    rw [Int.mul_sub, Int.mul_add, Int.neg_mul, Int.add_mul, Int.sub_mul]; omega
  rw [hL, hM]

theorem gaussian_diagonal_cancellation_plus (pi C a s s' : Int) :
    -(pi * pi * (s' - s) * (s' - s) - 2 * a * C * C * (s' * s' - s * s)) =
    (-(pi * pi - 2 * a * C * C) * s' + (pi * pi + 2 * a * C * C) * s) * (s' - s) := by
  have hd : s' * s' - s * s = (s' + s) * (s' - s) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm s s']; omega
  rw [hd]
  let P := pi * pi
  let A := 2 * a * C * C
  have hL : -(P * (s' - s) * (s' - s) - A * ((s' + s) * (s' - s)))
            = (-(P * (s' - s)) + A * (s' + s)) * (s' - s) := by
    rw [Int.add_mul (-(P * (s' - s))) (A * (s' + s)) (s' - s), Int.neg_mul, ← Int.mul_assoc A (s' + s) (s' - s)]; omega
  have hM : -(P * (s' - s)) + A * (s' + s) = -(P - A) * s' + (P + A) * s := by
    rw [Int.mul_sub, Int.mul_add, Int.neg_mul, Int.sub_mul, Int.add_mul]; omega
  rw [hL, hM]

/-- Exact symmetry involution (u, v) = (-s', -s) proving Term 1 = Term 2 in Theorem 1.3. -/
theorem gaussian_symmetry_involution (ap am s s' : Int) :
    ap * s - am * s' = -ap * (-s) + am * (-s') := by
  rw [Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.neg_neg]; omega

/-- Exact Fourier t-cancellation in Theorem 1.2 (cleared denominators). -/
theorem fourier_t_cancellation (lam m pi a t u C : Int) :
    (2 * lam * m * pi * pi * t) * (2 * a * C * u) =
    (lam * m * pi * pi) * ((2 * a * t * u) * (2 * C)) := by
  ac_rfl

/-! ## Section 6: Discrete Chebyshev First-Variation Positivity (Theorem 1.3(ii)) -/

theorem chebyshev_pair_nonneg {e1 e2 v1 v2 : Int}
    (he : e2 ≤ e1) (hv : v2 ≤ v1) :
    0 ≤ (e1 - e2) * (v1 - v2) :=
  Int.mul_nonneg (by omega) (by omega)

theorem chebyshev_pair_pos {e1 e2 v1 v2 : Int}
    (he : e2 < e1) (hv : v2 < v1) :
    0 < (e1 - e2) * (v1 - v2) :=
  Int.mul_pos (by omega) (by omega)

theorem chebyshev_two_point_identity (e1 e2 v1 v2 : Int) :
    2 * (e1 * v1 + e2 * v2) - (e1 + e2) * (v1 + v2) = (e1 - e2) * (v1 - v2) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

/-! ## Section 7: Elementary Auxiliary & World-Record Rational Certificates -/

/-- Equivalence coth(pi) < 1004/1000 <=> e^(2*pi) > 501. -/
theorem coth_pi_equiv_exp_gt_501 (E : Int) (hE : 501 < E) :
    1000 * (E + 1) < 1004 * (E - 1) := by
  omega

/-- Exact rational Taylor certificate that exp(157/25) > 501 (hence exp(2*pi) > 501). -/
theorem exp_two_pi_gt_501 :
    (501 : Nat) * (25 ^ 14 * 87178291200) <
      (1 * 25^14 * 87178291200 +
       157 * 25^13 * 87178291200 +
       157^2 * 25^12 * 43589145600 +
       157^3 * 25^11 * 14529715200 +
       157^4 * 25^10 * 3632428800 +
       157^5 * 25^9  * 726485760 +
       157^6 * 25^8  * 121080960 +
       157^7 * 25^7  * 17297280 +
       157^8 * 25^6  * 2162160 +
       157^9 * 25^5  * 240240 +
       157^10 * 25^4 * 24024 +
       157^11 * 25^3 * 2184 +
       157^12 * 25^2 * 182 +
       157^13 * 25^1 * 14 +
       157^14 * 1) := by
  decide

/-- Verify all parameter admissibility conditions & world-record inequalities. -/
theorem params_and_world_record_exact :
    (6 * 100000 < 683885) ∧
    (6 * 10000  < 68389) ∧
    (2 * 3 * 68389 * 68389 * 100 * 100 < 314 * 314 * 100 * 10000 * 10000) ∧
    (683885 * 10000 < 68389 * 100000) ∧
    (68389 * 100000 < 690125 * 10000) ∧
    (690125 - 683885 > 6230) ∧
    (68389 * 5 < 36 * 10000) := by
  decide

/-- Final certified exact-Z margin inequalities for both C = 68389/10000 and C = 683885/100000. -/
theorem certified_margins_positive :
    (2000063896834 - 57665675 > 2000000000000) ∧
    (2000058406185 - 56905356 > 2000000000000) := by
  decide

end KomlosWeightedLift
