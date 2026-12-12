import Pass.Margin

/-! The same extremal margin question on any nonempty terminal interval. -/
namespace Pass
open Finset

/-- Normalizer for budgets t+1 through b. -/
def tailScale (b t : ℕ) : ℕ := ∑ j ∈ Ico t b, layer b (combGap b) j

theorem tail_scale_pos {b t : ℕ} (ht : t < b) : 0 < tailScale b t := by
  have h : 1 ≤ layer b (combGap b) (b-1) := by
    have h0 : b-1 < b := by omega
    have h1 := single_le_sum (f := fun k => combGap b (k+1) * k.choose (b-1))
      (fun i _ => Nat.zero_le _) (mem_range.mpr h0)
    simpa [layer,combGap,show b-1+1 = b by omega,show b ≠ 0 by omega] using h1
  exact le_trans h (single_le_sum (f := layer b (combGap b)) (fun _ _ => Nat.zero_le _)
    (mem_Ico.mpr (by omega : t ≤ b-1 ∧ b-1 < b)))

theorem tail_margin_bound {b t N : ℕ} (hN : 0 < N) (ht : t < b) {a c : Histogram}
    (ha : total b a = N) (hc : total b c = N) {δ : ℚ} (hd : 0 ≤ δ)
    (h : ∀ k, t+1 ≤ k → k ≤ b →
      δ ≤ (-1 : ℚ)^k * (score b N c k - score b N a k)) :
    (tailScale b t : ℚ) * δ ≤ 1 := by
  let g := fun k => ((-1 : ℤ)^k * gap b a c k).toNat
  have lower (k : ℕ) (hk : t+1 ≤ k) (hb : k ≤ b) :
      (b.choose k : ℚ) * (N * δ) ≤ ((-1 : ℤ)^k * gap b a c k : ℤ) := by
    have he := mul_le_mul_of_nonneg_left (h k hk hb) (denom_pos hN hb).le
    push_cast
    rw [scale_gap hN hb]
    convert he using 1 <;> ring
  have nonneg (k : ℕ) (hk : t+1 ≤ k) (hb : k ≤ b) : 0 ≤ (-1 : ℤ)^k * gap b a c k := by
    have he := le_trans (by positivity) (lower k hk hb)
    exact_mod_cast he
  have feas : TailFeasible b (t+1) N (alt g) := by
    refine ⟨a,c,ha,hc,fun k hk hb => ?_⟩
    change _ = (-1 : ℤ)^k * ↑((-1 : ℤ)^k * gap b a c k).toNat
    rw [Int.toNat_of_nonneg (nonneg k hk hb),parity_square]
  have bound := (tail_feasible_iff b (t+1) N (by omega) _).mp feas
  rw [tail_alt_cost b t ht.le] at bound
  have goal : (tailScale b t : ℚ) * (N * δ) ≤ ↑(∑ j ∈ Ico t b, layer b g j) := by
    rw [tailScale,Nat.cast_sum,Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro j hj
    rw [layer,layer,Nat.cast_sum,Nat.cast_sum,sum_mul]
    apply sum_le_sum
    intro k hk
    by_cases hkj : j ≤ k
    · have h1 := (mem_Ico.mp hj).1.trans hkj
      have h2 : k+1 ≤ b := mem_range.mp hk
      have hg : (g (k+1) : ℚ) = ↑((-1 : ℤ)^(k+1) * gap b a c (k+1)) := by
        exact_mod_cast Int.toNat_of_nonneg (nonneg _ (Nat.succ_le_succ h1) h2)
      rw [Nat.cast_mul,Nat.cast_mul,hg,combGap,if_neg (Nat.succ_ne_zero _),mul_right_comm]
      exact mul_le_mul_of_nonneg_right (lower _ (Nat.succ_le_succ h1) h2) (by positivity)
    simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hkj)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N : ℚ))
  rw [mul_one,mul_left_comm]
  exact le_trans goal (by exact_mod_cast bound)

theorem tail_margin_attained {b t : ℕ} (ht : t < b) :
    ∃ a c : Histogram, total b a = tailScale b t ∧ total b c = tailScale b t ∧
      ∀ k, t+1 ≤ k → k ≤ b →
      (-1 : ℚ)^k * (score b (tailScale b t) c k - score b (tailScale b t) a k) =
        1 / tailScale b t := by
  have hN := tail_scale_pos ht
  have good : TailFeasible b (t+1) (tailScale b t) (alt (combGap b)) := by
    rw [tail_feasible_iff b _ _ (by omega),tail_alt_cost b t ht.le]
    exact le_rfl
  obtain ⟨a,c,ha,hc,e⟩ := good
  refine ⟨a,c,ha,hc,fun k h1 hk => ?_⟩
  have eq := scale_gap hN hk a c
  rw [e k h1 hk,alt,combGap,if_neg (by omega : k ≠ 0)] at eq
  push_cast at eq
  apply mul_left_cancel₀ (denom_pos hN hk).ne'
  rw [mul_left_comm,← eq,← mul_assoc,← mul_pow]
  have pos : (tailScale b t : ℚ) ≠ 0 := by positivity
  rw [show (-1 : ℚ) * (-1) = 1 by norm_num,one_pow,one_mul]
  field_simp

end Pass
