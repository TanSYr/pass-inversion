import Pass.Shift

/-! An exact lattice feasibility test for equally weighted prompt sets. -/
namespace Pass
open Finset

def total (b : ℕ) (a : Histogram) : ℕ := ∑ i ∈ range (b+1), a i
def diff (a c : Histogram) : Vector := fun i => (a i : ℤ) - c i
def gap (b : ℕ) (a c : Histogram) : Vector := shift b 1 (diff a c)
def pos (v : Vector) : Histogram := fun i => (v i).toNat
def neg (v : Vector) : Histogram := fun i => (-v i).toNat
def cost (b : ℕ) (d : Vector) := total b (pos (shift b (-1) d))

def Feasible (b N : ℕ) (d : Vector) : Prop :=
  ∃ a c : Histogram, total b a = N ∧ total b c = N ∧ ∀ k ≤ b, gap b a c k = d k

theorem split_parts (v : Vector) : diff (pos v) (neg v) = v := by
  funext i
  simp only [pos,neg,diff]
  omega

theorem gap_zero (b : ℕ) (a c : Histogram) : gap b a c 0 = (total b a : ℤ) - total b c := by
  simp [gap,shift,diff,total,sum_sub_distrib]

theorem balance (b : ℕ) {d : Vector} (hz : d 0 = 0) :
    total b (pos (shift b (-1) d)) = total b (neg (shift b (-1) d)) := by
  have h := gap_zero b (pos (shift b (-1) d)) (neg (shift b (-1) d))
  rw [gap,split_parts,realize b _ (Nat.zero_le b),hz] at h
  omega

/-- Padding two histograms by the same mass does not change the gaps. -/
def pad (a : Histogram) (m : ℕ) : Histogram := fun i => a i + if i = 0 then m else 0

theorem pad_total (b : ℕ) (a : Histogram) (m : ℕ) :
    total b (pad a m) = total b a + m := by simp [total,pad,sum_add_distrib]

theorem pad_gap (a c : Histogram) (m : ℕ) : diff (pad a m) (pad c m) = diff a c := by
  funext i
  simp [diff,pad]

theorem recover_diff {b : ℕ} {d : Vector} {a c : Histogram}
    (h : ∀ k ≤ b, gap b a c k = d k) {i : ℕ} (hi : i ≤ b) :
    shift b (-1) d i = diff a c i := by
  rw [← shift_congr (-1) h i]
  exact recover b _ hi

/-- Matching all common bins leaves exactly the minimum number of
unmatched prompts. No assumptions on the joint coupling are made. -/
theorem overlap {b : ℕ} {d : Vector} {a c : Histogram}
    (h : ∀ k ≤ b, gap b a c k = d k) :
    cost b d + (∑ i ∈ range (b+1), min (a i) (c i)) = total b a := by
  unfold cost total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [pos, recover_diff h (Nat.le_of_lt_succ (mem_range.mp hi)), diff]
  omega

theorem feasible_iff (b N : ℕ) (d : Vector) :
    Feasible b N d ↔ d 0 = 0 ∧ cost b d ≤ N := by
  constructor
  · rintro ⟨a,c,ha,hc,h⟩
    constructor
    · rw [← h 0 (Nat.zero_le b),gap_zero,ha,hc,sub_self]
    have := overlap h
    omega
  · rintro ⟨hz,hN⟩
    let v := shift b (-1) d
    let m := N - cost b d
    refine ⟨pad (pos v) m,pad (neg v) m,?_,?_,?_⟩
    · rw [pad_total]
      change cost b d + (N - cost b d) = N
      omega
    · rw [pad_total,← balance b hz]
      change cost b d + (N - cost b d) = N
      omega
    intro k hk
    rw [gap,pad_gap,split_parts]
    exact realize b d hk

theorem twice_cost (b : ℕ) {d : Vector} (hz : d 0 = 0) :
    2 * cost b d = ∑ i ∈ range (b+1), (shift b (-1) d i).natAbs := by
  rw [two_mul,cost]
  have aux (v : Vector) : total b (pos v) + total b (neg v) =
      ∑ i ∈ range (b+1), (v i).natAbs := by
    unfold total
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold pos neg
    omega
  simpa only [← balance b hz] using aux (shift b (-1) d)

end Pass
