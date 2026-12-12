import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Cast.Order

/-! The upper triangular Pascal transform and its exact inverse. -/
namespace Pass
open Finset

abbrev Vector := ℕ → ℤ
abbrev Histogram := ℕ → ℕ

/-- Coefficients of P(z+t) for a degree-at-most-b polynomial P. -/
def shift (b : ℕ) (t : ℤ) (a : Vector) (j : ℕ) :=
  ∑ i ∈ range (b+1), a i * i.choose j * t^(i-j)

theorem shift_congr {b : ℕ} (t : ℤ) {a c : Vector} (h : ∀ i ≤ b, a i = c i) (j : ℕ) :
    shift b t a j = shift b t c j := by
  apply sum_congr rfl
  intro i hi
  rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem shorten {M : Type*} [AddCommMonoid M] {m n : ℕ} (h : m ≤ n)
    (f : ℕ → M) (hz : ∀ i, m < i → f i = 0) :
    ∑ i ∈ range (n+1), f i = ∑ i ∈ range (m+1), f i := by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  exact fun i _ hi => hz i (by simp only [mem_range] at hi; omega)

theorem kernel (b i j : ℕ) (x y : ℤ) (hi : i ≤ b) :
    (∑ k ∈ range (b+1), (i.choose k : ℤ) * x^(i-k) * k.choose j * y^(k-j)) =
    (i.choose j : ℤ) * (x+y)^(i-j) := by
  rw [shorten hi _ (by intro k hk; simp [Nat.choose_eq_zero_of_lt hk])]
  by_cases hj : j ≤ i
  · rw [← sum_range_add_sum_Ico _ (by omega : j ≤ i+1),
        sum_eq_zero (by intro k hk; simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]),
        zero_add,sum_Ico_eq_sum_range,show i+1-j = i-j+1 by omega,
        add_comm x y,add_pow,mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have he : (i.choose (j+k) : ℤ) * (j+k).choose j =
        i.choose j * ((i-j).choose k : ℤ) := by
      exact_mod_cast (Nat.choose_mul (n := i) (k := j+k) (s := j) (by omega) (by omega) |>.trans
        (by rw [Nat.add_sub_cancel_left]))
    rw [Nat.add_sub_cancel_left,← Nat.sub_sub]
    calc
      _ = ((i.choose (j+k) : ℤ) * (j+k).choose j) * (x^(i-j-k) * y^k) := by ring
      _ = _ := by rw [he]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : i < j),Nat.cast_zero,zero_mul]
    apply sum_eq_zero
    intro k hk
    have h := mem_range.mp hk
    simp [Nat.choose_eq_zero_of_lt (by omega : k < j)]

theorem shift_shift (b : ℕ) (x y : ℤ) (a : Vector) (j : ℕ) :
    shift b y (shift b x a) j = shift b (x+y) a j := by
  unfold shift
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [mul_assoc (a i), ← kernel b i j x y (Nat.le_of_lt_succ (mem_range.mp hi)),mul_sum]
  apply sum_congr rfl
  intros
  ring

theorem shift_zero (b : ℕ) (a : Vector) {j : ℕ} (hj : j ≤ b) :
    shift b 0 a j = a j := by
  unfold shift
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp
  intro i _ hij
  rcases lt_or_gt_of_ne hij with h | h
  · simp [Nat.choose_eq_zero_of_lt h]
  · simp [zero_pow (by omega : i-j ≠ 0)]

theorem recover (b : ℕ) (a : Vector) {i : ℕ} (hi : i ≤ b) :
    shift b (-1) (shift b 1 a) i = a i := by
  rw [shift_shift,add_neg_cancel,shift_zero b a hi]

theorem realize (b : ℕ) (a : Vector) {i : ℕ} (hi : i ≤ b) :
    shift b 1 (shift b (-1) a) i = a i := by
  rw [shift_shift,neg_add_cancel,shift_zero b a hi]

end Pass
