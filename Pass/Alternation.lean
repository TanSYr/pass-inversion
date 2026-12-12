import Pass.Cost

/-! Sharp task thresholds under strict alternation and isolated discrepancies. -/
namespace Pass
open Finset

def alt (g : ℕ → ℕ) : Vector := fun k => (-1 : ℤ)^k * g k
def weight (b : ℕ) (g : ℕ → ℕ) := ∑ j ∈ range b, 2^j * g (j+1)

/-- Every nonzero contribution to a fixed inverse bin has the same sign. -/
theorem inverse_alt (b : ℕ) (g : ℕ → ℕ) (i : ℕ) :
    shift b (-1) (alt g) i =
      (-1 : ℤ)^i * ↑(∑ k ∈ range (b+1), g k * k.choose i) := by
  simp only [shift,alt,Nat.cast_sum,Nat.cast_mul,mul_sum]
  apply sum_congr rfl
  intro k _
  by_cases h : i ≤ k
  · have e : (-1 : ℤ)^k = (-1 : ℤ)^i * (-1 : ℤ)^(k-i) := by
      rw [← pow_add, Nat.add_sub_of_le h]
    have a : (-1 : ℤ)^(k-i) * (-1 : ℤ)^(k-i) = 1 := by rw [← mul_pow]; simp
    rw [e]
    calc
      _ = (-1 : ℤ)^i * (g k * (k.choose i : ℤ)) *
          ((-1 : ℤ)^(k-i) * (-1 : ℤ)^(k-i)) := by ring
      _ = _ := by rw [a,mul_one]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]

theorem alt_cost (b : ℕ) (g : ℕ → ℕ) (h0 : g 0 = 0) :
    cost b (alt g) = weight b g := by
  have aux := twice_cost b (d := alt g) (by simp [alt,h0])
  simp only [inverse_alt, Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_neg,
    Int.natAbs_one,one_pow,one_mul,Int.natAbs_natCast] at aux
  rw [sum_comm] at aux
  simp_rw [← mul_sum] at aux
  have inner (k : ℕ) (hk : k ∈ range (b+1)) :
      g k * (∑ i ∈ range (b+1), k.choose i) = g k * 2^k := by
    rw [shorten (Nat.le_of_lt_succ (mem_range.mp hk)) _
      (fun _ h => Nat.choose_eq_zero_of_lt h),Nat.sum_range_choose]
  rw [sum_congr rfl inner,sum_range_succ',h0,zero_mul,add_zero] at aux
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [aux,weight,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [pow_succ]
  ring

theorem alt_feasible (b N : ℕ) (g : ℕ → ℕ) (h0 : g 0 = 0) :
    Feasible b N (alt g) ↔ weight b g ≤ N := by
  rw [feasible_iff,alt_cost b g h0]
  simp [alt,h0]

def unitGaps : Histogram := fun k => if k = 0 then 0 else 1

theorem unit_weight (b : ℕ) : weight b unitGaps = 2^b - 1 := by
  have h : weight b unitGaps + 1 = 2^b := by
    unfold weight
    induction b with
    | zero => simp
    | succ b ih =>
      rw [sum_range_succ,show unitGaps (b+1) = 1 by simp [unitGaps],mul_one,pow_succ]
      omega
  omega

/-- Start with either model by interchanging the histograms. -/
def Alternates (b N : ℕ) :=
  ∃ g : Histogram, g 0 = 0 ∧ (∀ k, 1 ≤ k → k ≤ b → 1 ≤ g k) ∧ Feasible b N (alt g)

theorem sharp (b N : ℕ) : Alternates b N ↔ 2^b - 1 ≤ N := by
  constructor
  · rintro ⟨g,hg,hpos,h⟩
    rw [← unit_weight]
    refine le_trans ?_ ((alt_feasible b N g hg).mp h)
    apply sum_le_sum
    intro k hk
    change 2^k * unitGaps (k+1) ≤ _
    rw [show unitGaps (k+1) = 1 by simp [unitGaps]]
    exact Nat.mul_le_mul_left _ (hpos _ (by omega) (mem_range.mp hk))
  · intro h
    refine ⟨unitGaps,rfl,fun k hk _ => ?_,?_⟩
    · simp [unitGaps,Nat.ne_of_gt hk]
    rwa [alt_feasible b N unitGaps rfl,unit_weight]

def spike (j m : ℕ) : Histogram := fun k => if k = j+1 then m else 0

/-- Only budget j+1 differs and the absolute integer discrepancy is m. -/
theorem isolated (b N j m : ℕ) (hj : j < b) :
    Feasible b N (alt (spike j m)) ↔ 2^j * m ≤ N := by
  rw [alt_feasible b N _ (by simp [spike]),weight]
  simp [spike, mul_ite, hj]

end Pass
