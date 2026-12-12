import Pass.Threshold

/-! A sharp, sample-count-independent bound on the smallest signed gap. -/
namespace Pass
open Finset

def combGap (b : ℕ) : Histogram := fun k => if k = 0 then 0 else b.choose k
def scale (b : ℕ) := weight b (combGap b)

theorem scale_sum (b : ℕ) : scale b = ∑ j ∈ range b, 2^j * b.choose (j+1) := by
  simp [scale,weight,combGap]

theorem scale_value (b : ℕ) : 2 * scale b + 1 = 3^b := by
  have h := add_pow (2 : ℕ) 1 b
  rw [sum_range_succ'] at h
  simp [Nat.cast_id] at h
  rw [scale_sum,mul_sum,← show 2+1 = 3 from rfl,h]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem scale_pos {b : ℕ} (hb : 0 < b) : 0 < scale b := by
  have h := scale_value b
  have h' : 3 ≤ 3^b := by simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) hb)
  omega

/-- Evaluating the translated polynomial at -2 gives a parity contrast
of the two histograms, bounded whether or not the ranking alternates. -/
theorem contrast (b : ℕ) (a c : Histogram) :
    (∑ k ∈ range (b+1), gap b a c k * (-2 : ℤ)^k) ≤
      ↑(total b a) + ↑(total b c) := by
  have h := shift_shift b 1 (-2) (diff a c) 0
  change shift b (-2) (gap b a c) 0 = shift b (-1) (diff a c) 0 at h
  have h' : (∑ k ∈ range (b+1), gap b a c k * (-2 : ℤ)^k) =
      ∑ i ∈ range (b+1), diff a c i * (-1 : ℤ)^i := by
    simpa [shift] using h
  rw [h',total,total,Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  clear hi
  have e : (-1 : ℤ)^i = 1 ∨ (-1 : ℤ)^i = -1 := by
    induction i with
    | zero => simp
    | succ j ih => rcases ih with h | h <;> simp [pow_succ,h]
  unfold diff
  rcases e with e | e <;> rw [e] <;> simp <;> omega

/-- If the signed gap at each positive budget is at least δ,
then δ times the normalizer (3^b - 1)/2 is at most one. -/
theorem margin_bound {b N : ℕ} (hN : 0 < N) {a c : Histogram}
    (ha : total b a = N) (hc : total b c = N) (δ : ℚ)
    (h : ∀ k, 1 ≤ k → k ≤ b →
      δ ≤ (-1 : ℚ)^k * (score b N c k - score b N a k)) :
    (scale b : ℚ) * δ ≤ 1 := by
  have up := contrast b a c
  rw [sum_range_succ',gap_zero,ha,hc,sub_self,zero_mul,add_zero] at up
  have uq : (∑ j ∈ range b, (gap b a c (j+1) : ℚ) * (-2 : ℚ)^(j+1)) ≤
      (N : ℚ) + N := by exact_mod_cast up
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (N : ℚ))
  rw [mul_one,two_mul,scale_sum,Nat.cast_sum,sum_mul,mul_sum]
  refine le_trans (sum_le_sum ?_) uq
  intro j hj
  have hj' : j+1 ≤ b := mem_range.mp hj
  rw [scale_gap hN hj',Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have h' := mul_le_mul_of_nonneg_left (h (j+1) (by omega) hj')
    (by positivity : 0 ≤ ((N : ℚ) + N) * (2^j * (b.choose (j+1) : ℚ)))
  rw [mul_assoc ((N : ℚ)+N)] at h'
  refine h'.trans_eq ?_
  rw [show (-2 : ℚ)^(j+1) = (-1 : ℚ)^(j+1) * (2^j * 2) by
        rw [← pow_succ,← mul_pow]; norm_num]
  ring

/-- A flat signed margin equal to 1/scale is attained simultaneously. -/
theorem margin_attained {b : ℕ} (hb : 0 < b) :
    ∃ a c : Histogram, total b a = scale b ∧ total b c = scale b ∧
      ∀ k, 1 ≤ k → k ≤ b →
      (-1 : ℚ)^k * (score b (scale b) c k - score b (scale b) a k) = 1 / scale b := by
  have hN := scale_pos hb
  have good : Feasible b (scale b) (alt (combGap b)) :=
    (alt_feasible b _ _ (by simp [combGap])).mpr le_rfl
  obtain ⟨a,c,ha,hc,e⟩ := good
  refine ⟨a,c,ha,hc,fun k h1 hk => ?_⟩
  have eq := scale_gap hN hk a c
  rw [e k hk,alt,combGap,if_neg (by omega : k ≠ 0)] at eq
  push_cast at eq
  apply mul_left_cancel₀ (denom_pos hN hk).ne'
  rw [mul_left_comm,← eq,← mul_assoc,← mul_pow]
  have pos : (scale b : ℚ) ≠ 0 := by positivity
  rw [show (-1 : ℚ) * (-1) = 1 by norm_num,one_pow,one_mul]
  field_simp

end Pass
