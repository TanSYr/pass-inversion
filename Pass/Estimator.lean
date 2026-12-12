import Pass.Alternation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Connect the integer criterion directly to averaged empirical pass@k. -/
namespace Pass
open Finset

/-- The bins count prompts with exactly i failed candidate outputs.
The denominator uses the declared common prompt count N. -/
def score (b N : ℕ) (a : Histogram) (k : ℕ) : ℚ :=
  1 - (∑ i ∈ range (b+1), (a i : ℚ) * i.choose k) / (N * (b.choose k : ℚ))

theorem denom_pos {b N k : ℕ} (hN : 0 < N) (hk : k ≤ b) :
    0 < (N : ℚ) * b.choose k := by
  exact mul_pos (by exact_mod_cast hN) (by exact_mod_cast Nat.choose_pos hk)

theorem scale_gap {b N k : ℕ} (hN : 0 < N) (hk : k ≤ b) (a c : Histogram) :
    (gap b a c k : ℚ) = N * (b.choose k : ℚ) * (score b N c k - score b N a k) := by
  simp only [gap,shift,diff,one_pow,mul_one,Int.cast_sum,Int.cast_mul,Int.cast_sub,
    Int.cast_natCast,sub_mul,sum_sub_distrib,score]
  have h := (denom_pos hN hk).ne'
  rw [show ∀ x y z : ℚ, (1 - y / z) - (1 - x / z) = (x-y)/z by
    intro x y z; rw [sub_div]; ring]
  exact (mul_div_cancel₀ _ h).symm

theorem score_iff {b N : ℕ} (hN : 0 < N) (d : Vector) (hz : d 0 = 0) :
    (∃ a c : Histogram, total b a = N ∧ total b c = N ∧
      ∀ k, 1 ≤ k → k ≤ b →
      (N : ℚ) * b.choose k * (score b N c k - score b N a k) = d k) ↔ cost b d ≤ N := by
  have fe := feasible_iff b N d
  rw [and_iff_right hz] at fe
  rw [← fe]
  constructor
  · rintro ⟨a,c,ha,hc,h⟩
    refine ⟨a,c,ha,hc,fun k hk => ?_⟩
    by_cases h0 : k = 0
    · rw [h0,gap_zero,ha,hc,sub_self,hz]
    have hh := h k (by omega) hk
    rw [← scale_gap hN hk] at hh
    exact_mod_cast hh
  · rintro ⟨a,c,ha,hc,h⟩
    refine ⟨a,c,ha,hc,fun k _ hk => ?_⟩
    rw [← scale_gap hN hk,h k hk]

def Strict (b N : ℕ) : Prop :=
  ∃ a c : Histogram, total b a = N ∧ total b c = N ∧
    ∀ k, 1 ≤ k → k ≤ b → 0 < (-1 : ℚ)^k * (score b N c k - score b N a k)

theorem sign_iff {b N k : ℕ} (hN : 0 < N) (hk : k ≤ b) (a c : Histogram) :
    0 < (-1 : ℚ)^k * (score b N c k - score b N a k) ↔
      0 < (-1 : ℤ)^k * gap b a c k := by
  rw [← mul_pos_iff_of_pos_left (denom_pos hN hk),mul_left_comm,← scale_gap hN hk]
  norm_cast

theorem parity_square (k : ℕ) (z : ℤ) : (-1 : ℤ)^k * ((-1 : ℤ)^k * z) = z := by
  rw [← mul_assoc,← mul_pow]; simp

/-- Exact sharp threshold with comparisons on rational empirical scores. -/
theorem strict_iff {b N : ℕ} (hN : 0 < N) :
    Strict b N ↔ 2^b - 1 ≤ N := by
  rw [← sharp]
  constructor
  · rintro ⟨a,c,ha,hc,h⟩
    let g := fun k => ((-1 : ℤ)^k * gap b a c k).toNat
    have hp (k : ℕ) (h1 : 1 ≤ k) (hk : k ≤ b) :=
      (sign_iff hN hk a c).mp (h k h1 hk)
    have gz : gap b a c 0 = 0 := by rw [gap_zero,ha,hc,sub_self]
    refine ⟨g,by simp [g,gz],?_,a,c,ha,hc,?_⟩
    · intro k h1 hk
      unfold g
      have := hp k h1 hk
      omega
    intro k hk
    by_cases h0 : k = 0
    · simp [h0,gz,alt,g]
    change _ = (-1 : ℤ)^k * ↑((-1 : ℤ)^k * gap b a c k).toNat
    rw [Int.toNat_of_nonneg (hp k (by omega) hk).le,parity_square]
  · rintro ⟨g,_,hp,a,c,ha,hc,h⟩
    refine ⟨a,c,ha,hc,fun k h1 hk => ?_⟩
    rw [sign_iff hN hk,h k hk,alt,parity_square]
    have := hp k h1 hk
    omega

end Pass
