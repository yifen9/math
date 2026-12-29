module

public import P0060.Basic

public section

namespace P0060

open B0174.Statements

universe u

theorem comm_linearCombination {F : Type*} [Field F] {n k : ℕ}
    (A : Fin k → Matrix (Fin n) (Fin n) F) (x y : Fin k → F) :
    (∑ i, x i • A i) * (∑ j, y j • A j) - (∑ j, y j • A j) * (∑ i, x i • A i) =
      ∑ i, ∑ j, (x i * y j) • (A i * A j - A j * A i) := by
  have h1 : (∑ i, x i • A i) * (∑ j, y j • A j) = ∑ i, ∑ j, (x i * y j) • (A i * A j) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm]
  have h2 : (∑ j, y j • A j) * (∑ i, x i • A i) = ∑ i, ∑ j, (x i * y j) • (A j * A i) := by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, mul_comm (y j) (x i)]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_sub]

theorem cor_linearLie (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k) (η : ℝ)
    (hη : 0 < η) :
    ∃ (n : ℕ) (f : (Fin k → F) →ₗ[F] Matrix (Fin n) (Fin n) F), 0 < n ∧
      (∀ i, IsUnit (f (Pi.single i 1))) ∧
      (∀ x y, ((f x * f y - f y * f x).rank : ℝ) < η * n) ∧
      ∀ (n' : ℕ) (g : (Fin k → F) →ₗ[F] Matrix (Fin n') (Fin n') F),
        (∀ x y, g x * g y = g y * g x) →
        ∃ i, (n : ℝ) / (644 * 10 ^ 13) ≤ padDist (f (Pi.single i 1)) (g (Pi.single i 1)) ∧
          ((min n n' : ℕ) : ℝ) / (644 * 10 ^ 13) ≤
            padDist (f (Pi.single i 1)) (g (Pi.single i 1)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (k : ℝ) ^ 2 * (η / (k : ℝ) ^ 2) = η := mul_div_cancel₀ η (pow_ne_zero 2 hk0.ne')
  obtain ⟨n, A, hn, hu, hc, hfar⟩ := B0174.R0440.{u} F k hk (η / (k : ℝ) ^ 2)
    (div_pos hη (pow_pos hk0 2))
  have hf : ∀ i, Fintype.linearCombination F A (Pi.single i 1) = A i := fun i => by
    rw [Fintype.linearCombination_apply_single, one_smul]
  refine ⟨n, Fintype.linearCombination F A, hn, fun i => by rw [hf]; exact hu i, ?_, ?_⟩
  · intro x y
    rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
      comm_linearCombination]
    have h1 : ((∑ i, ∑ j, (x i * y j) • (A i * A j - A j * A i)).rank : ℝ) ≤
        ∑ i, ∑ j, ((A i * A j - A j * A i).rank : ℝ) := by
      have h : (∑ i, ∑ j, (x i * y j) • (A i * A j - A j * A i)).rank ≤
          ∑ i, ∑ j, (A i * A j - A j * A i).rank := by
        refine (rank_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        exact (rank_sum_le _ _).trans (Finset.sum_le_sum fun j _ => rank_smul_le _ _)
      exact_mod_cast h
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have h2 : ∑ i : Fin k, ∑ j : Fin k, ((A i * A j - A j * A i).rank : ℝ) <
        ∑ i : Fin k, ∑ j : Fin k, η / (k : ℝ) ^ 2 * n :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ =>
        Finset.sum_lt_sum_of_nonempty hne fun j _ => hc i j
    have e : ∀ c : ℝ, ∑ _i : Fin k, ∑ _j : Fin k, c = (k : ℝ) ^ 2 * c := fun c => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [e, ← mul_assoc, hk2] at h2
    linarith
  · intro n' g hg
    obtain ⟨i, hi⟩ := hfar n' (fun i => g (Pi.single i 1)) fun i j => hg _ _
    refine ⟨i, ?_, ?_⟩
    · rw [hf]
      exact hi
    · rw [hf]
      refine le_trans ?_ hi
      gcongr
      exact_mod_cast min_le_left n n'

end P0060
