import Pass.Estimator

/-! Sharp feasibility when only the budgets s, ..., b are reported. -/
namespace Pass
open Finset

/-- All bins below s are free. Ignore those bins in the inverse. -/
def tail (s : ℕ) (v : Vector) : Vector := fun i => if s ≤ i then v i else 0

def tailCost (b s : ℕ) (d : Vector) :=
  let v := tail s (shift b (-1) d)
  max (total b (pos v)) (total b (neg v))

def TailFeasible (b s N : ℕ) (d : Vector) : Prop :=
  ∃ a c : Histogram, total b a = N ∧ total b c = N ∧
    ∀ k, s ≤ k → k ≤ b → gap b a c k = d k

theorem shift_tail {b s i : ℕ} {v w : Vector} (t : ℤ)
    (h : ∀ k, s ≤ k → k ≤ b → v k = w k) (hi : s ≤ i) :
    shift b t v i = shift b t w i := by
  apply sum_congr rfl
  intro k hk
  by_cases hs : s ≤ k
  · rw [h k hs (Nat.le_of_lt_succ (mem_range.mp hk))]
  simp [Nat.choose_eq_zero_of_lt (by omega : k < i)]

theorem tail_recover {b s i : ℕ} {d : Vector} {a c : Histogram}
    (h : ∀ k, s ≤ k → k ≤ b → gap b a c k = d k) (hs : s ≤ i) (hi : i ≤ b) :
    shift b (-1) d i = diff a c i := by
  rw [← shift_tail (-1) h hs]
  exact recover b _ hi

theorem tail_feasible_iff (b s N : ℕ) (hs : 1 ≤ s) (d : Vector) :
    TailFeasible b s N d ↔ tailCost b s d ≤ N := by
  let v := tail s (shift b (-1) d)
  constructor
  · rintro ⟨a,c,ha,hc,h⟩
    have bounds (i : ℕ) (hi : i ∈ range (b+1)) :
        pos v i ≤ a i ∧ neg v i ≤ c i := by
      by_cases hsi : s ≤ i
      · simp only [pos,neg,v,tail,if_pos hsi,
          tail_recover h hsi (Nat.le_of_lt_succ (mem_range.mp hi)),diff]
        omega
      simp [pos,neg,v,tail,hsi]
    exact max_le ((sum_le_sum fun i hi => (bounds i hi).1).trans_eq ha)
      ((sum_le_sum fun i hi => (bounds i hi).2).trans_eq hc)
  · intro h
    have hp : total b (pos v) ≤ N := (max_le_iff.mp h).1
    have hn : total b (neg v) ≤ N := (max_le_iff.mp h).2
    let a := pad (pos v) (N - total b (pos v))
    let c := pad (neg v) (N - total b (neg v))
    refine ⟨a,c,?_,?_,fun k hk hkb => ?_⟩
    · unfold a; rw [pad_total]; omega
    · unfold c; rw [pad_total]; omega
    have eq (i : ℕ) (hi : s ≤ i) (_ : i ≤ b) : diff a c i = shift b (-1) d i := by
      have ne : i ≠ 0 := by omega
      have e := congrFun (split_parts v) i
      simpa only [diff,a,c,pad,if_neg ne,add_zero,v,tail,if_pos hi] using e
    rw [gap,shift_tail 1 eq hk,realize b d hkb]

end Pass
