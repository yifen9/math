module

public import P0017Scalar.Theorems

public section

universe u

namespace P0017Scalar

open B0073 B0126.Network
open scoped ENNReal

theorem cor_scalar_solution_degree_three (N : Network) (hcap : ∀ e, N.cap e = 1)
    (hloop : ∀ e, (N.ends e).1 ≠ (N.ends e).2) :
    ∃ X : Network, X.IsSimple ∧ (∀ e, X.cap e = 1) ∧ X.HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => (X.ends e).1 = v ∨ (X.ends e).2 = v).card ≤ 3) ∧
      Fintype.card X.S = Fintype.card N.S ∧
      Fintype.card X.V ≤
        11 * (Fintype.card N.V + Fintype.card N.E + 2 * Fintype.card N.S) ^ 4 ∧
      (∀ (F : Type u) [Field F], N.AchievesRate F 1 1 → X.AchievesRate F 1 1) ∧
      (∀ (K : Type u) [Field K], X.linearCodingCapacity K ≤ N.linearCodingCapacity K) ∧
      X.fractionalFlowRate ≤ N.fractionalFlowRate := by
  obtain ⟨X, hs, hc, hl, hdeg, hS, hV, -, -, hF, hK, hflow⟩ :=
    thm_scalar_realization.{u} N 1 1 one_pos one_pos hcap hloop
  refine ⟨X, hs, hc, hl, hdeg, ?_, ?_, hF, fun K _ => ?_, ?_⟩
  · simpa only [one_mul] using hS
  · simpa only [one_mul, mul_one] using hV
  · simpa only [Nat.cast_one, one_mul] using hK K
  · simpa only [Nat.cast_one, one_mul] using hflow

theorem cor_primes_scalar_degree_three (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ N : Network, N.IsSimple ∧ (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
      (∀ v, (Finset.univ.filter fun e => (N.ends e).1 = v ∨ (N.ends e).2 = v).card ≤ 3) ∧
      N.fractionalFlowRate ≤ ENNReal.ofReal δ ∧
      ∀ (K : Type u) [Field K],
        ((∃ p ∈ P, CharP K p) → N.linearCodingCapacity K = 1 ∧ N.AchievesRate K 1 1) ∧
        (CharZero K → N.linearCodingCapacity K ≤ ENNReal.ofReal δ) := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, hn⟩ : ∃ n, n = P.sup (Nat.count Nat.Prime) + m + 1 := ⟨_, rfl⟩
  have hle : ((2 : ℝ≥0∞) ^ n)⁻¹ ≤ ENNReal.ofReal δ := by
    have h1 : ((2 : ℝ≥0∞) ^ n)⁻¹ = ENNReal.ofReal ((2 ^ n)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat]
    rw [h1]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← inv_pow, ← one_div]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : m ≤ n)).trans hm.le
  obtain ⟨N, hs, hc, hl, hdeg, hflow, hK⟩ := thm_first_primes_scalar.{u} n (by omega)
  refine ⟨N, hs, hc, hl, hdeg, hflow.trans hle, fun K _ => ⟨fun ⟨p, hp, hchar⟩ => ?_,
    fun h0 => ((hK K).2 h0).trans hle⟩⟩
  have hcount : Nat.count Nat.Prime p ≤ P.sup (Nat.count Nat.Prime) := Finset.le_sup hp
  refine (hK K).1 ⟨Nat.count Nat.Prime p, by omega, ?_⟩
  rw [Nat.nth_count (hP p hp)]
  exact hchar

theorem cor_split_achievesRate {N : Network} {K : Type*} [Field K] {k n : ℕ}
    {C : List (N.Transmission K (N.S × Fin k))} (hC : N.IsLinearCode Prod.fst C)
    (hload : ∀ e, N.load C e ≤ n) : (splitNetwork N k n).AchievesRate K 1 1 :=
  ⟨(splitNetwork N k n).scheduledCode (splitDirection C n) (splitVector C n) (splitStage C n),
    Network.isLinearCode_scheduledCode (split_causal hC hload) split_decode,
    fun x => le_of_eq (Network.load_scheduledCode (N := splitNetwork N k n) _ _ _ x)⟩

end P0017Scalar
