import Pass.Tail

/-! On a terminal interval the exact reversal threshold is a binomial tail.
Write s=t+1 for the first reported positive budget. -/
namespace Pass
open Finset

def layer (b : ℕ) (g : Histogram) (j : ℕ) : ℕ :=
  ∑ k ∈ range b, g (k+1) * k.choose j

theorem layer_end (b : ℕ) (g : Histogram) : layer b g b = 0 := by
  apply sum_eq_zero
  intro k hk
  simp [Nat.choose_eq_zero_of_lt (mem_range.mp hk)]

theorem inverse_step (b : ℕ) (g : Histogram) (j : ℕ) :
    shift b (-1) (alt g) (j+1) =
      (-1 : ℤ)^(j+1) * ↑(layer b g j + layer b g (j+1)) := by
  rw [inverse_alt,sum_range_succ']
  simp only [Nat.choose_zero_succ,mul_zero,add_zero,Nat.choose_succ_succ,mul_add,
    sum_add_distrib,layer]

theorem tail_total (b t : ℕ) (v : Vector) (f : ℤ → ℕ) (hf : f 0 = 0) :
    (∑ i ∈ range (b+1), f (tail (t+1) v i)) =
      ∑ j ∈ Ico t b, f (v (j+1)) := by
  rw [sum_range_succ']
  have eq : Ico t b = (range b).filter (fun j => t ≤ j) := by
    ext
    simp [and_comm]
  rw [eq,sum_filter]
  simp only [tail,Nat.succ_le_succ_iff,show ¬ t+1 ≤ 0 by omega,if_false,hf,add_zero]
  apply sum_congr rfl
  intro i _
  split <;> simp [hf]

theorem mass_identity (S : Finset ℕ) (x : Vector) :
    (↑(2 * max (∑ i ∈ S, (x i).toNat) (∑ i ∈ S, (-x i).toNat)) : ℤ) =
      (∑ i ∈ S, ↑(x i).natAbs) + ↑(∑ i ∈ S, x i).natAbs := by
  have posSum : (↑(∑ i ∈ S, (x i).toNat) : ℤ) + ↑(∑ i ∈ S, (-x i).toNat) =
      ∑ i ∈ S, ↑(x i).natAbs := by
    rw [Nat.cast_sum,Nat.cast_sum,← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by omega)
  have subSum : (↑(∑ i ∈ S, (x i).toNat) : ℤ) - ↑(∑ i ∈ S, (-x i).toNat) =
      ∑ i ∈ S, x i := by
    rw [Nat.cast_sum,Nat.cast_sum,← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by omega)
  omega

/-- The absolute first differences telescope after the signs are removed.
This is valid for any nonnegative finite layer, not just binomial ones. -/
theorem mass_steps (b t : ℕ) (ht : t ≤ b) (u : Histogram) (hu : u b = 0)
    (x : Vector) (hx : ∀ i, x i = (-1 : ℤ)^(i+1) * ↑(u i + u (i+1))) :
    max (∑ i ∈ Ico t b, (x i).toNat) (∑ i ∈ Ico t b, (-x i).toNat) =
      ∑ i ∈ Ico t b, u i := by
  have signed : (∑ i ∈ Ico t b, x i).natAbs = u t := by
    let f : Vector := fun i => (-1 : ℤ)^i * u i
    have step (i : ℕ) : x i = f (i+1) - f i := by
      rw [hx,pow_succ]
      simp only [f,pow_succ,Nat.cast_add]
      ring
    simp_rw [step]
    rw [sum_Ico_sub f ht]
    simp [f,hu,Int.natAbs_mul,Int.natAbs_pow]
  have plain (i : ℕ) : (↑(x i).natAbs : ℤ) = ↑(u i) + ↑(u (i+1)) := by
    simp [hx,Int.natAbs_mul,Int.natAbs_pow]; omega
  have h := mass_identity (Ico t b) x
  rw [signed] at h
  simp_rw [plain] at h
  rw [sum_add_distrib] at h
  have h' := sum_Ico_sub (fun i => (u i : ℤ)) ht
  simp only [hu,Nat.cast_zero,sum_sub_distrib] at h'
  have e : (↑(∑ i ∈ Ico t b, u i) : ℤ) = ∑ i ∈ Ico t b, (u i : ℤ) := Nat.cast_sum _ _
  omega

theorem tail_alt_cost (b t : ℕ) (ht : t ≤ b) (g : Histogram) :
    tailCost b (t+1) (alt g) = ∑ j ∈ Ico t b, layer b g j := by
  unfold tailCost total pos neg
  dsimp only
  rw [tail_total b t _ (fun z => z.toNat) rfl, tail_total b t _ (fun z => (-z).toNat) rfl]
  exact mass_steps b t ht (layer b g) (layer_end b g)
    (fun i => shift b (-1) (alt g) (i+1)) (inverse_step b g)

end Pass
