module

public import P0068.Theorems

@[expose] public section

noncomputable section

namespace P0068

open B0189 B0189.Statements

theorem amplification_of_exponent {G H : Graph} {n m t k : ℕ} (hn : 0 < n) (hm : 5 * n < m)
    (hd : IsFittingPencilDegeneration G n m t) (ht : haemersBound H ≤ 5)
    (hGH : MaximallyEntangledInDimension 6 G H)
    (hk : (t * (k : ℝ) + 1) < ((m : ℝ) / (5 * (n : ℝ))) ^ k) :
    ∃ C : Graph, C.n = m ^ k ∧
      MaximallyEntangledInDimension (6 ^ k) (edgeless (m ^ k))
        (strongProduct (strongPower H k) C) ∧
      haemersBound (strongProduct (strongPower H k) C) < (↑(m ^ k) : ℝ) := by
  obtain ⟨C, hc, hu, _, hf⟩ := (auxiliaryGraphs G n m t hn (by omega) hd).2 k
  refine ⟨C, hc, hf H 6 hGH, ?_⟩
  have hle := (haemersBound_strongPower_le H k).trans
    (pow_le_pow_left₀ (haemersBound_nonneg _) ht k)
  have hw : (0 : ℝ) < 5 * (n : ℝ) := by positivity
  rw [div_pow, lt_div_iff₀ (pow_pos hw k)] at hk
  rw [Nat.cast_pow]
  refine (haemersBound_strongProduct_le _ _).trans_lt ?_
  refine lt_of_le_of_lt (mul_le_mul hle hu (haemersBound_nonneg C) (by positivity)) ?_
  convert hk using 1
  ring

theorem exponent_exists {n m t : ℕ} (hn : 0 < n) (hm : 5 * n < m) :
    (t * ((2 * t * (5 * n) ^ 2 + 1 : ℕ) : ℝ) + 1) <
      ((m : ℝ) / (5 * (n : ℝ))) ^ (2 * t * (5 * n) ^ 2 + 1) := by
  have he : (t * ((2 * t * (5 * n) ^ 2 + 1 : ℕ) : ℝ) + 1) *
      ((5 * n : ℕ) : ℝ) ^ (2 * t * (5 * n) ^ 2 + 1) < (m : ℝ) ^ (2 * t * (5 * n) ^ 2 + 1) :=
    pow_gt_linear_mul_pow (by positivity) hm t
  have hw : (0 : ℝ) < 5 * (n : ℝ) := by positivity
  rw [div_pow, lt_div_iff₀ (pow_pos hw _)]
  push_cast at he ⊢
  exact he

theorem cor_leastExponent {G H : Graph} {n m t : ℕ} (hn : 0 < n) (hm : 5 * n < m)
    (hd : IsFittingPencilDegeneration G n m t) (ht : haemersBound H ≤ 5)
    (hGH : MaximallyEntangledInDimension 6 G H) :
    ∃ k : ℕ, IsLeast {k : ℕ | 0 < k ∧ (t * (k : ℝ) + 1) < ((m : ℝ) / (5 * (n : ℝ))) ^ k} k ∧
      ∃ C : Graph, C.n = m ^ k ∧
        MaximallyEntangledInDimension (6 ^ k) (edgeless (m ^ k))
          (strongProduct (strongPower H k) C) ∧
        haemersBound (strongProduct (strongPower H k) C) < (↑(m ^ k) : ℝ) := by
  let S := {k : ℕ | 0 < k ∧ (t * (k : ℝ) + 1) < ((m : ℝ) / (5 * (n : ℝ))) ^ k}
  have hne : S.Nonempty := ⟨_, Nat.succ_pos _, exponent_exists hn hm⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  exact ⟨sInf S, ⟨hmem, fun _ h => Nat.sInf_le h⟩,
    amplification_of_exponent hn hm hd ht hGH hmem.2⟩

end P0068

end
