module

public import P0019.Theorems

@[expose] public section

namespace P0019

open B0077

theorem cor_choi_approximation {n q : ℕ} (hq : 2 ≤ q) (hn : 0 < n)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) :
    ∃ (σ : Equiv.Perm (Fin n)) (M : ℕ) (c : Fin M → ℂ)
      (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) (H : ℝ),
      (∀ a i, V a i ∈ Matrix.unitaryGroup (Fin q) ℂ) ∧ 0 ≤ H ∧
      H ≤ n * truncatedQaryEntropy (q * q) (500 * (312 * ((∑ I : Finset (Fin n),
        ⨅ J : Finset (Fin n), vonNeumannEntropy (reducedState (D := fun _ => q) (choiVector U)
          (I.disjSum J))) / 2 ^ n)) / n) ∧
      (M : ℝ) ≤ n * Real.exp (n * Real.sqrt (H / n + 1 / n) +
          Real.sqrt (n * q * (n * Real.sqrt (H / n + 1 / n)))) ^ 2 + 2 ∧
      ∑ a, ‖c a‖ ≤ Real.exp (n * Real.sqrt (H / n + 1 / n) +
          Real.sqrt (n * q * (n * Real.sqrt (H / n + 1 / n)))) ∧
      frobeniusNorm (U - permutationOperator σ * ∑ a, c a • productOperator (V a)) /
          Real.sqrt (q ^ n) ≤ Real.sqrt (Real.sqrt (H / n)) + Real.sqrt (1 / n) :=
  exists_unitary_approximation hq hn hU

theorem cor_choi_entropy_le {n q M : ℕ} (hq : 0 < q)
    {U : Matrix (Fin n → Fin q) (Fin n → Fin q) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin q) ℂ) (π : Equiv.Perm (Fin n)) (c : Fin M → ℂ)
    (V : Fin M → Fin n → Matrix (Fin q) (Fin q) ℂ) :
    (∑ I : Finset (Fin n), ⨅ J : Finset (Fin n), vonNeumannEntropy
      (reducedState (D := fun _ => q) (choiVector U) (I.disjSum J))) / 2 ^ n ≤
        1 + Real.logb 2 M + (frobeniusNorm (U - permutationOperator π *
          ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 *
            (2 * n * Real.logb 2 q) := by
  rw [div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ _I : Finset (Fin n), (1 + Real.logb 2 M + (frobeniusNorm (U -
        permutationOperator π * ∑ a, c a • productOperator (V a)) / Real.sqrt (q ^ n)) ^ 2 *
          (2 * n * Real.logb 2 q)) :=
        Finset.sum_le_sum fun I _ => iInf_vonNeumannEntropy_choiVector_le hq hU π c V I
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

theorem cor_relabelling (n : ℕ) (T : EntropyFunction n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ K : Finset (Fin n),
      T.entropy K (K.map σ.toEmbedding) ≤ 312 * ((∑ I, T.minimum I) / 2 ^ n) :=
  T.exists_perm_entropy_le

end P0019
