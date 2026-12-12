import Pass.Terminal

/-! The terminal interval theorem for exact empirical scores. -/
namespace Pass
open Finset

/-- First reported budget s. -/
def StrictTail (b s N : ℕ) : Prop :=
  ∃ a c : Histogram, total b a = N ∧ total b c = N ∧
    ∀ k, s ≤ k → k ≤ b → 0 < (-1 : ℚ)^k * (score b N c k - score b N a k)

theorem layer_unit (b j : ℕ) : layer b unitGaps j = b.choose (j+1) := by
  unfold layer
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ]
    simp [unitGaps,add_comm]

theorem layer_lower {b t : ℕ} {g : Histogram}
    (hg : ∀ k, t+1 ≤ k → k ≤ b → 1 ≤ g k) {j : ℕ} (hj : t ≤ j) :
    b.choose (j+1) ≤ layer b g j := by
  rw [← layer_unit]
  apply sum_le_sum
  intro k hk
  by_cases h : j ≤ k
  · apply Nat.mul_le_mul_right
    rw [show unitGaps (k+1) = 1 by simp [unitGaps]]
    exact hg _ (by omega) (mem_range.mp hk)
  simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem tail_unit (b t : ℕ) (ht : t ≤ b) :
    tailCost b (t+1) (alt unitGaps) = ∑ k ∈ Icc (t+1) b, b.choose k := by
  rw [tail_alt_cost b t ht,← Nat.Ico_succ_right,sum_Ico_eq_sum_range,sum_Ico_eq_sum_range]
  simp only [Nat.succ_eq_add_one,Nat.add_sub_add_right,layer_unit,add_right_comm t 1]

/-- No requirements are placed on any budget smaller than t+1.
The lower bound and the attaining pair apply to all sample counts b. -/
theorem terminal_iff {b t N : ℕ} (hN : 0 < N) (ht : t ≤ b) :
    StrictTail b (t+1) N ↔ (∑ k ∈ Icc (t+1) b, b.choose k) ≤ N := by
  rw [← tail_unit b t ht]
  constructor
  · rintro ⟨a,c,ha,hc,h⟩
    let g := fun k => ((-1 : ℤ)^k * gap b a c k).toNat
    have hp (k : ℕ) (hk : t+1 ≤ k) (hb : k ≤ b) :=
      (sign_iff hN hb a c).mp (h k hk hb)
    have hg (k : ℕ) (hk : t+1 ≤ k) (hb : k ≤ b) : 1 ≤ g k := by
      have := hp k hk hb
      unfold g
      omega
    have feas : TailFeasible b (t+1) N (alt g) := by
      refine ⟨a,c,ha,hc,fun k hk hb => ?_⟩
      change _ = (-1 : ℤ)^k * ↑((-1 : ℤ)^k * gap b a c k).toNat
      rw [Int.toNat_of_nonneg (hp k hk hb).le,parity_square]
    refine le_trans ?_ ((tail_feasible_iff b (t+1) N (by omega) _).mp feas)
    rw [tail_alt_cost b t ht,tail_alt_cost b t ht]
    apply sum_le_sum
    intro j hj
    rw [layer_unit]
    exact layer_lower hg (mem_Ico.mp hj).1
  · intro h
    obtain ⟨a,c,ha,hc,eq⟩ := (tail_feasible_iff b (t+1) N (by omega) _).mpr h
    refine ⟨a,c,ha,hc,fun k hk hb => ?_⟩
    rw [sign_iff hN hb,eq k hk hb,alt,parity_square]
    simp [unitGaps,show k ≠ 0 by omega]

theorem eight_four {N : ℕ} (h : 0 < N) :
    StrictTail 8 4 N ↔ 163 ≤ N := by
  rw [terminal_iff (t := 3) h (by decide)]
  rw [show (∑ k ∈ Icc (3+1) 8, Nat.choose 8 k) = 163 by decide]

theorem eight_all {N : ℕ} (h : 0 < N) : Strict 8 N ↔ 255 ≤ N := by
  rw [strict_iff h]; rfl

end Pass
