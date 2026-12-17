/-!
# VISTACert.ExactFieldRatCore
Constructive Pure-`Init` KoalaBear prime field `Fp` (`P = 2^31 - 2^24 + 1 = 2130706433`),
exact constructive rationals `RatQ`, and exact integer vector/matrix primitives.
Zero Mathlib, zero `sorryAx`, zero `Classical.choice`.
-/

namespace VISTACert

/-- KoalaBear prime modulus `P = 2^31 - 2^24 + 1 = 2130706433`. -/
def koalaBearP : Nat := 2130706433

theorem koalaBearP_pos : 0 < koalaBearP := by decide

theorem koalaBearP_gt_one : 1 < koalaBearP := by decide

theorem koalaBearP_formula : koalaBearP = 2 ^ 31 - 2 ^ 24 + 1 := by decide

/-- Element of the KoalaBear prime field `F_P`. -/
structure Fp where
  val : Nat
  hlt : val < koalaBearP
  deriving DecidableEq, Repr

namespace Fp

theorem ext {a b : Fp} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  simp only [mk.injEq]
  exact h

def ofNat (n : Nat) : Fp :=
  ⟨n % koalaBearP, Nat.mod_lt n koalaBearP_pos⟩

def zero : Fp := ⟨0, koalaBearP_pos⟩

def one : Fp := ⟨1, koalaBearP_gt_one⟩

def add (a b : Fp) : Fp := ofNat (a.val + b.val)

def mul (a b : Fp) : Fp := ofNat (a.val * b.val)

theorem val_ofNat (n : Nat) : (ofNat n).val = n % koalaBearP := rfl

theorem ofNat_val (a : Fp) : ofNat a.val = a := by
  apply ext
  exact Nat.mod_eq_of_lt a.hlt

theorem add_comm (a b : Fp) : add a b = add b a := by
  apply ext
  show (a.val + b.val) % koalaBearP = (b.val + a.val) % koalaBearP
  rw [Nat.add_comm]

theorem add_assoc (a b c : Fp) : add (add a b) c = add a (add b c) := by
  apply ext
  show ((a.val + b.val) % koalaBearP + c.val) % koalaBearP =
    (a.val + (b.val + c.val) % koalaBearP) % koalaBearP
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem add_zero (a : Fp) : add a zero = a := by
  apply ext
  show (a.val + 0) % koalaBearP = a.val
  rw [Nat.add_zero]
  exact Nat.mod_eq_of_lt a.hlt

theorem mul_comm (a b : Fp) : mul a b = mul b a := by
  apply ext
  show (a.val * b.val) % koalaBearP = (b.val * a.val) % koalaBearP
  rw [Nat.mul_comm]

theorem mul_assoc (a b c : Fp) : mul (mul a b) c = mul a (mul b c) := by
  apply ext
  show ((a.val * b.val) % koalaBearP * c.val) % koalaBearP =
    (a.val * ((b.val * c.val) % koalaBearP)) % koalaBearP
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem mul_one (a : Fp) : mul a one = a := by
  apply ext
  show (a.val * 1) % koalaBearP = a.val
  rw [Nat.mul_one]
  exact Nat.mod_eq_of_lt a.hlt

theorem one_mul (a : Fp) : mul one a = a := by
  rw [mul_comm, mul_one]

theorem mul_left_comm (a b c : Fp) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

/-- Padding-1 slot factor: active slots contribute `(alpha + h)`, padding slots contribute `1`. -/
def slotFactor (active : Bool) (alpha h : Fp) : Fp :=
  if active then add alpha h else one

theorem slotFactor_active (alpha h : Fp) : slotFactor true alpha h = add alpha h := rfl

theorem slotFactor_inactive (alpha h : Fp) : slotFactor false alpha h = one := rfl

theorem mul_slotFactor_inactive (acc alpha h : Fp) :
    mul acc (slotFactor false alpha h) = acc := by
  rw [slotFactor_inactive, mul_one]

end Fp

/-! ### Constructive Exact Rationals (`RatQ`) -/

/-- Constructive exact rational `num / den` with positive natural denominator `den > 0`. -/
structure RatQ where
  num     : Int
  den     : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

namespace RatQ

def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩

def zero : RatQ := ofInt 0

def one : RatQ := ofInt 1

def eqv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def le (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def lt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance instDecidableEqv (a b : RatQ) : Decidable (eqv a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) = b.num * (a.den : Int)))

instance instDecidableLe (a b : RatQ) : Decidable (le a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

instance instDecidableLt (a b : RatQ) : Decidable (lt a b) :=
  inferInstanceAs (Decidable (a.num * (b.den : Int) < b.num * (a.den : Int)))

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def sub (a b : RatQ) : RatQ := add a (neg b)

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : RatQ) : RatQ :=
  ⟨Int.ofNat a.num.natAbs, a.den, a.den_pos⟩

theorem den_int_pos (a : RatQ) : (0 : Int) < (a.den : Int) :=
  Int.ofNat_lt.mpr a.den_pos

theorem toNat_pos_of_pos {z : Int} (hz : (0 : Int) < z) : 0 < z.toNat := by
  cases z with
  | ofNat n =>
    simp only [Int.toNat]
    exact Int.ofNat_lt.mp hz
  | negSucc n =>
    exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hz (Int.negSucc_lt_zero n)))

theorem ofNat_toNat_of_pos {z : Int} (hz : (0 : Int) < z) : (z.toNat : Int) = z := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    exact False.elim (Int.lt_irrefl 0 (Int.lt_trans hz (Int.negSucc_lt_zero n)))

/-- Constructive exact division `a / b` requiring a proof that `b.num > 0`. -/
def divPos (a b : RatQ) (hb : (0 : Int) < b.num) : RatQ :=
  ⟨a.num * (b.den : Int), a.den * b.num.toNat, Nat.mul_pos a.den_pos (toNat_pos_of_pos hb)⟩

theorem eqv_refl (a : RatQ) : eqv a a := rfl

theorem eqv_symm {a b : RatQ} (h : eqv a b) : eqv b a := h.symm

theorem int_mul_right_cancel {x y c : Int} (hc : (0 : Int) < c) (h : x * c = y * c) : x = y := by
  have hne : c ≠ 0 := Int.ne_of_gt hc
  exact Int.eq_of_mul_eq_mul_right hne h

theorem int_le_of_mul_pos_right {x y c : Int} (hc : (0 : Int) < c) (h : x * c ≤ y * c) : x ≤ y := by
  if hxy : x ≤ y then
    exact hxy
  else
    have hlt : y < x := Int.lt_of_not_ge hxy
    have hsub : (0 : Int) < x - y := Int.sub_pos.mpr hlt
    have hmul : (0 : Int) < (x - y) * c := Int.mul_pos hsub hc
    have hmul' : (0 : Int) < x * c - y * c := by
      rw [← Int.sub_mul]
      exact hmul
    have hgt : y * c < x * c := Int.sub_pos.mp hmul'
    exact False.elim (Int.not_le.mpr hgt h)

theorem eqv_trans {a b c : RatQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have h1 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc
      a.num * (c.den : Int) * (b.den : Int)
          = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
      _ = c.num * (a.den : Int) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  exact int_mul_right_cancel (den_int_pos b) h1

theorem le_refl (a : RatQ) : le a a := Int.le_refl _

theorem le_trans {a b c : RatQ} (hab : le a b) (hbc : le b c) : le a c := by
  unfold le at *
  have hdb : (0 : Int) < (b.den : Int) := den_int_pos b
  have hdc : (0 : Int) ≤ (c.den : Int) := Int.le_of_lt (den_int_pos c)
  have hda : (0 : Int) ≤ (a.den : Int) := Int.le_of_lt (den_int_pos a)
  have h1 : a.num * (b.den : Int) * (c.den : Int) ≤ b.num * (a.den : Int) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab hdc
  have h2 : b.num * (c.den : Int) * (a.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc hda
  have hmid : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have h3 : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.le_trans h1 (hmid ▸ h2)
  have h4 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by
    have hl : a.num * (c.den : Int) * (b.den : Int) = a.num * (b.den : Int) * (c.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    have hr : c.num * (a.den : Int) * (b.den : Int) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [hl, hr]
    exact h3
  exact int_le_of_mul_pos_right hdb h4

theorem add_comm_eqv (a b : RatQ) : eqv (add a b) (add b a) := by
  unfold eqv add
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)) (b.num * (a.den : Int))]
  rw [Int.mul_comm (b.den : Int) (a.den : Int)]

theorem add_sub_cancel_eqv (a b : RatQ) : eqv (sub (add a b) b) a := by
  unfold eqv sub add neg
  simp only [Int.natCast_mul]
  have hsub : (a.num * (b.den : Int) + b.num * (a.den : Int)) * (b.den : Int) +
      (-b.num) * ((a.den : Int) * (b.den : Int)) = a.num * ((b.den : Int) * (b.den : Int)) := by
    rw [Int.add_mul, Int.neg_mul]
    have h1 : b.num * (a.den : Int) * (b.den : Int) = b.num * ((a.den : Int) * (b.den : Int)) :=
      Int.mul_assoc _ _ _
    rw [h1, Int.add_assoc, Int.add_right_neg, Int.add_zero, Int.mul_assoc]
  rw [hsub]
  rw [Int.mul_assoc, Int.mul_comm ((b.den : Int) * (b.den : Int)) (a.den : Int),
    ← Int.mul_assoc (a.den : Int) (b.den : Int) (b.den : Int), ← Int.mul_assoc]

theorem abs_le_of_bounds {a b : RatQ} (hlo : le (neg b) a) (hhi : le a b) : le (abs a) b := by
  unfold le abs neg at *
  cases h : a.num with
  | ofNat n =>
    simp only [h] at hhi ⊢
    exact hhi
  | negSucc n =>
    simp only [h, Int.natAbs_negSucc] at hlo ⊢
    have hneg : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
    have h1 : (-b.num) * (a.den : Int) ≤ Int.negSucc n * (b.den : Int) := hlo
    have h2 : -(Int.negSucc n * (b.den : Int)) ≤ -((-b.num) * (a.den : Int)) :=
      Int.neg_le_neg h1
    rw [← Int.neg_mul, ← Int.neg_mul, Int.neg_neg, hneg] at h2
    exact h2

theorem le_of_eqv {a b : RatQ} (h : eqv a b) : le a b :=
  Int.le_of_eq h

theorem le_of_eqv_left {a a' b : RatQ} (he : eqv a a') (hle : le a b) : le a' b :=
  le_trans (le_of_eqv (eqv_symm he)) hle

theorem le_of_eqv_right {a b b' : RatQ} (he : eqv b b') (hle : le a b) : le a b' :=
  le_trans hle (le_of_eqv he)

theorem mul_comm_eqv (a b : RatQ) : eqv (mul a b) (mul b a) := by
  unfold eqv mul
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem mul_assoc_eqv (a b c : RatQ) : eqv (mul (mul a b) c) (mul a (mul b c)) := by
  unfold eqv mul
  simp only [Int.natCast_mul]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem add_assoc_eqv (a b c : RatQ) : eqv (add (add a b) c) (add a (add b c)) := by
  unfold eqv add
  simp only [Int.natCast_mul]
  have hL : ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
      c.num * ((a.den : Int) * (b.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) +
      (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc]
    have h0 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) :=
      Int.mul_assoc _ _ _
    have h1 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    have h2 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc]
    rw [h0, h1, h2]
  rw [hL, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem imul4 (p q r s : Int) : (p * q) * (r * s) = (p * r) * (q * s) := by
  rw [Int.mul_assoc p q (r * s), ← Int.mul_assoc q r s, Int.mul_comm q r,
    Int.mul_assoc r q s, ← Int.mul_assoc p r (q * s)]

theorem add_congr_eqv {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  unfold eqv add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
      a'.num * (b'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [imul4, ha, Int.mul_comm (b.den : Int) (b'.den : Int), ← imul4,
      Int.mul_comm (a.den : Int) (b.den : Int), Int.mul_comm (b.den : Int) (a.den : Int)]
  have h2 : b.num * (a.den : Int) * ((a'.den : Int) * (b'.den : Int)) =
      b'.num * (a'.den : Int) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.mul_comm (a'.den : Int) (b'.den : Int), imul4, hb,
      Int.mul_comm (a.den : Int) (a'.den : Int), ← imul4,
      Int.mul_comm (b.den : Int) (a.den : Int)]
  rw [h1, h2]

theorem mul_congr_eqv {a a' b b' : RatQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  unfold eqv mul at *
  simp only [Int.natCast_mul]
  rw [imul4, ha, hb, ← imul4]

theorem mul_add_eqv (a b c : RatQ) : eqv (mul a (add b c)) (add (mul a b) (mul a c)) := by
  unfold eqv mul add
  simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num b.num (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) (c.den : Int)]
    rw [Int.mul_assoc (a.num * b.num) ((a.den : Int) * (c.den : Int))]
    apply congrArg ((a.num * b.num) * ·)
    rw [Int.mul_comm ((a.den : Int) * (b.den : Int)) ((a.den : Int) * (c.den : Int))]
    rw [← Int.mul_assoc (c.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (c.den : Int)) (c.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_comm (c.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]
  have h2 : a.num * (c.num * (b.den : Int)) * (((a.den : Int) * (b.den : Int)) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by
    rw [← Int.mul_assoc a.num c.num (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) (b.den : Int)]
    rw [Int.mul_assoc (a.num * c.num) ((a.den : Int) * (b.den : Int))]
    apply congrArg ((a.num * c.num) * ·)
    rw [← Int.mul_assoc (b.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_comm (b.den : Int) ((a.den : Int) * (b.den : Int))]
    rw [Int.mul_assoc ((a.den : Int) * (b.den : Int)) (b.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_comm (b.den : Int) ((a.den : Int) * (c.den : Int))]
    rw [Int.mul_assoc (a.den : Int) (c.den : Int) (b.den : Int), Int.mul_comm (c.den : Int) (b.den : Int)]
  rw [h1, h2]

theorem mul_neg_eqv (a b : RatQ) : eqv (mul a (neg b)) (neg (mul a b)) := by
  unfold eqv mul neg
  rw [Int.mul_neg]

theorem add_le_add {a b c d : RatQ} (hab : le a b) (hcd : le c d) : le (add a c) (add b d) := by
  unfold le add at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
      b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hnn : (0 : Int) ≤ (c.den : Int) * (d.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (den_int_pos c)) (Int.le_of_lt (den_int_pos d))
    have h := Int.mul_le_mul_of_nonneg_right hab hnn
    have hL : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
        a.num * (b.den : Int) * ((c.den : Int) * (d.den : Int)) := imul4 _ _ _ _
    have hR : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
        b.num * (a.den : Int) * ((c.den : Int) * (d.den : Int)) := by
      rw [imul4, Int.mul_comm (d.den : Int) (c.den : Int)]
    rw [hL, hR]
    exact h
  have h2 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) ≤
      d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    have hnn : (0 : Int) ≤ (a.den : Int) * (b.den : Int) :=
      Int.mul_nonneg (Int.le_of_lt (den_int_pos a)) (Int.le_of_lt (den_int_pos b))
    have h := Int.mul_le_mul_of_nonneg_right hcd hnn
    have hL : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
        c.num * (d.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_comm (b.den : Int) (d.den : Int), imul4]
    have hR : d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) =
        d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) := by
      rw [Int.mul_comm (a.den : Int) (c.den : Int), imul4, Int.mul_comm (b.den : Int) (a.den : Int)]
    rw [hL, hR]
    exact h
  exact Int.add_le_add h1 h2

theorem neg_le_neg {a b : RatQ} (h : le a b) : le (neg b) (neg a) := by
  unfold le neg at *
  rw [Int.neg_mul, Int.neg_mul]
  exact Int.neg_le_neg h

theorem mul_le_mul_nonneg_left {c a b : RatQ} (hc : (0 : Int) ≤ c.num) (hab : le a b) :
    le (mul c a) (mul c b) := by
  unfold le mul at *
  simp only [Int.natCast_mul]
  have hnn : (0 : Int) ≤ c.num * (c.den : Int) :=
    Int.mul_nonneg hc (Int.le_of_lt (den_int_pos c))
  have h := Int.mul_le_mul_of_nonneg_left hab hnn
  have hL : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
      c.num * (c.den : Int) * (a.num * (b.den : Int)) := imul4 _ _ _ _
  have hR : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
      c.num * (c.den : Int) * (b.num * (a.den : Int)) := imul4 _ _ _ _
  rw [hL, hR]
  exact h

theorem divPos_le_divPos_of_le {a b d : RatQ} (hd : (0 : Int) < d.num) (hab : le a b) :
    le (divPos a d hd) (divPos b d hd) := by
  unfold le divPos at *
  simp only [Int.natCast_mul, ofNat_toNat_of_pos hd]
  have hnn : (0 : Int) ≤ (d.den : Int) * d.num :=
    Int.mul_nonneg (Int.le_of_lt (den_int_pos d)) (Int.le_of_lt hd)
  have h := Int.mul_le_mul_of_nonneg_right hab hnn
  have hL : a.num * (d.den : Int) * ((b.den : Int) * d.num) =
      a.num * (b.den : Int) * ((d.den : Int) * d.num) := imul4 _ _ _ _
  have hR : b.num * (d.den : Int) * ((a.den : Int) * d.num) =
      b.num * (a.den : Int) * ((d.den : Int) * d.num) := imul4 _ _ _ _
  rw [hL, hR]
  exact h

theorem mul_pos_num {a b : RatQ} (ha : (0 : Int) < a.num) (hb : (0 : Int) < b.num) :
    (0 : Int) < (mul a b).num :=
  Int.mul_pos ha hb

theorem add_pos_nonneg_num {a b : RatQ} (ha : (0 : Int) < a.num) (hb : (0 : Int) ≤ b.num) :
    (0 : Int) < (add a b).num := by
  unfold add
  have h1 : (0 : Int) < a.num * (b.den : Int) := Int.mul_pos ha (den_int_pos b)
  have h2 : (0 : Int) ≤ b.num * (a.den : Int) := Int.mul_nonneg hb (Int.le_of_lt (den_int_pos a))
  exact Int.add_pos_of_pos_of_nonneg h1 h2

end RatQ

/-! ### Exact Integer Vectors & Matrices (Pure Structural Recursion, 0 Axioms) -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | a :: as, ys =>
    match ys with
    | [] => 0
    | b :: bs => a * b + dotInt as bs

theorem dotInt_nil_left (y : List Int) : dotInt [] y = 0 := rfl

theorem dotInt_nil_right (x : List Int) : dotInt x [] = 0 := by
  cases x <;> rfl

theorem dotInt_comm (x y : List Int) : dotInt x y = dotInt y x := by
  induction x generalizing y with
  | nil => rw [dotInt_nil_left, dotInt_nil_right]
  | cons a as ih =>
    cases y with
    | nil => rfl
    | cons b bs =>
      change a * b + dotInt as bs = b * a + dotInt bs as
      rw [Int.mul_comm a b, ih bs]

def vecScale (c : Int) (v : List Int) : List Int :=
  v.map (fun a => c * a)

def vecAdd : List Int → List Int → List Int
  | [], _ => []
  | a :: as, ys =>
    match ys with
    | [] => []
    | b :: bs => (a + b) :: vecAdd as bs

theorem vecScale_length (c : Int) (v : List Int) : (vecScale c v).length = v.length :=
  List.length_map _

theorem vecAdd_length (u v : List Int) (h : u.length = v.length) : (vecAdd u v).length = u.length := by
  induction u generalizing v with
  | nil => rfl
  | cons a as ih =>
    cases v with
    | nil => simp at h
    | cons b bs =>
      change (vecAdd as bs).length + 1 = as.length + 1
      exact congrArg Nat.succ (ih bs (Nat.succ.inj h))

theorem dotInt_vecScale_left (c : Int) (u x : List Int) :
    dotInt (vecScale c u) x = c * dotInt u x := by
  induction u generalizing x with
  | nil =>
    change 0 = c * 0
    rw [Int.mul_zero]
  | cons a as ih =>
    cases x with
    | nil =>
      change 0 = c * 0
      rw [Int.mul_zero]
    | cons b bs =>
      change c * a * b + dotInt (vecScale c as) bs = c * (a * b + dotInt as bs)
      rw [ih bs, Int.mul_add, Int.mul_assoc]

theorem dotInt_vecAdd_left (u v x : List Int) (huv : u.length = v.length) (hux : u.length = x.length) :
    dotInt (vecAdd u v) x = dotInt u x + dotInt v x := by
  induction u generalizing v x with
  | nil =>
    cases v with
    | nil =>
      cases x with
      | nil => rfl
      | cons _ _ => cases hux
    | cons _ _ => cases huv
  | cons a as ih =>
    cases v with
    | nil => cases huv
    | cons b bs =>
      cases x with
      | nil => cases hux
      | cons c cs =>
        change (a + b) * c + dotInt (vecAdd as bs) cs = (a * c + dotInt as cs) + (b * c + dotInt bs cs)
        rw [ih bs cs (Nat.succ.inj huv) (Nat.succ.inj hux), Int.add_mul]
        rw [Int.add_assoc, Int.add_assoc]
        apply congrArg (a * c + ·)
        rw [← Int.add_assoc, Int.add_comm (b * c) (dotInt as cs), Int.add_assoc]

theorem dotInt_replicate_zero (d : Nat) (x : List Int) :
    dotInt (List.replicate d 0) x = 0 := by
  induction d generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | nil => rfl
    | cons b bs =>
      change 0 * b + dotInt (List.replicate n 0) bs = 0
      rw [Int.zero_mul, Int.zero_add, ih bs]

/-- Matrix-vector product `P * x` where `P` is stored row-major. -/
def matVecMul (P : List (List Int)) (x : List Int) : List Int :=
  P.map (fun row => dotInt row x)

/-- Adjoint matrix-vector product `P^T * u` in `Z^d` (pure structural recursion on `P`). -/
def matTransposeVecMul : List (List Int) → List Int → Nat → List Int
  | [], _, d => List.replicate d 0
  | row :: rows, us, d =>
    match us with
    | [] => List.replicate d 0
    | ui :: rest => vecAdd (vecScale ui row) (matTransposeVecMul rows rest d)

theorem matTransposeVecMul_length (P : List (List Int)) (u : List Int) (d : Nat)
    (hRows : ∀ r ∈ P, r.length = d) :
    (matTransposeVecMul P u d).length = d := by
  induction P generalizing u with
  | nil => simp [matTransposeVecMul]
  | cons row rows ih =>
    cases u with
    | nil => simp [matTransposeVecMul]
    | cons ui us =>
      have hrow : row.length = d := hRows row (List.mem_cons_self ..)
      have hrows : ∀ r ∈ rows, r.length = d := fun r hr => hRows r (List.mem_cons_of_mem _ hr)
      have htail : (matTransposeVecMul rows us d).length = d := ih us hrows
      have hsc : (vecScale ui row).length = d := by rw [vecScale_length, hrow]
      change (vecAdd (vecScale ui row) (matTransposeVecMul rows us d)).length = d
      rw [vecAdd_length (vecScale ui row) (matTransposeVecMul rows us d) (hsc.trans htail.symm), hsc]

/-- Exact squared Euclidean distance `||x - y||_2^2` in `Z` (pure structural recursion). -/
def sqL2Int : List Int → List Int → Int
  | [], _ => 0
  | a :: as, ys =>
    match ys with
    | [] => 0
    | b :: bs => (a - b) * (a - b) + sqL2Int as bs

theorem sqL2Int_nonneg (x y : List Int) : (0 : Int) ≤ sqL2Int x y := by
  induction x generalizing y with
  | nil => exact Int.le_refl 0
  | cons a as ih =>
    cases y with
    | nil => exact Int.le_refl 0
    | cons b bs =>
      change (0 : Int) ≤ (a - b) * (a - b) + sqL2Int as bs
      have hsq : (0 : Int) ≤ (a - b) * (a - b) := by
        cases Int.le_total 0 (a - b) with
        | inl h => exact Int.mul_nonneg h h
        | inr h =>
          have hneg : (0 : Int) ≤ -(a - b) := Int.neg_nonneg_of_nonpos h
          have hm : (0 : Int) ≤ (-(a - b)) * (-(a - b)) := Int.mul_nonneg hneg hneg
          rw [Int.neg_mul_neg] at hm
          exact hm
      exact Int.add_nonneg hsq (ih bs)

theorem sqL2Int_self (x : List Int) : sqL2Int x x = 0 := by
  induction x with
  | nil => rfl
  | cons a as ih =>
    change (a - a) * (a - a) + sqL2Int as as = 0
    rw [Int.sub_self, Int.mul_zero, Int.zero_add, ih]

theorem sqL2Int_comm (x y : List Int) : sqL2Int x y = sqL2Int y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a as ih =>
    cases y with
    | nil => rfl
    | cons b bs =>
      change (a - b) * (a - b) + sqL2Int as bs = (b - a) * (b - a) + sqL2Int bs as
      have hsq : (a - b) * (a - b) = (b - a) * (b - a) := by
        have hneg : b - a = -(a - b) := (Int.neg_sub a b).symm
        rw [hneg, Int.neg_mul_neg]
      rw [hsq, ih bs]

end VISTACert
