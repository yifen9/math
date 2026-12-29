module

public import B0157

public section

namespace P0024Mixed

open Finset Matrix Filter Topology B0034.Statements B0061.Statements B0157.Statements

universe u

theorem thm_mixed_rank : KroneckerProductRankClassification.{u} := B0157.R0383

theorem prop_triangular_deficit : UpperTriangularKroneckerRankDeficit.{u} := B0157.R0384

theorem thm_mixed_rank_upper (D : ℕ) (K : Type u) [Field K] (k : ℕ) (d : Fin k → ℕ)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hA : ∀ i, IsUnit (A i)) (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) ∧
      min a b - bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) /
          ((∏ i, d i : ℕ) : ℝ) ≤
        6000 * ((D : ℝ) + 1) ^ 2 * 2 ^ D / Real.sqrt (Real.log (2 + nonMonomialCount A)) :=
  B0157.R0383.1 D K k d A hd hA a b ha0 ha1 hb0 hb1

theorem thm_mixed_rank_converse (D m₀ : ℕ) (hD : 1 ≤ D) (K : Type u) [Field K] (k : ℕ)
    (d : Fin k → ℕ) (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K) (hd : ∀ i, 1 ≤ d i ∧ d i ≤ D)
    (hm : nonMonomialCount A ≤ m₀) :
    (1 / 2 : ℝ) ^ (1 + D ^ m₀) ≤
      1 / 2 - bernoulliAvg (1 / 2) (1 / 2) (fun I J => (subRank (kronProd A) I J : ℝ)) /
        ((∏ i, d i : ℕ) : ℝ) :=
  B0157.R0383.2 D m₀ hD K k d A hd hm

theorem thm_mixed_rank_uniform (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ (K : Type u) [Field K] (k : ℕ) (d : Fin k → ℕ)
      (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) K),
      (∀ i, 1 ≤ d i ∧ d i ≤ D) → (∀ i, IsUnit (A i)) → m₀ ≤ nonMonomialCount A →
      ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        |bernoulliAvg a b (fun I J => (subRank (kronProd A) I J : ℝ)) / ((∏ i, d i : ℕ) : ℝ) -
          min a b| ≤ ε :=
  B0157.classification_uniform D hε

theorem thm_mixed_rank_limit (D : ℕ) (L : ℕ → Type u) [∀ n, Field (L n)] (k : ℕ → ℕ)
    (d : ∀ n, Fin (k n) → ℕ) (A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n))
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D) (hA : ∀ n i, IsUnit (A n i)) :
    ((∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        |bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
            ((∏ i, d n i : ℕ) : ℝ) - min a b| ≤ ε) ↔
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop) ∧
    ((∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 →
        Tendsto (fun n => bernoulliAvg a b (fun I J => (subRank (kronProd (A n)) I J : ℝ)) /
            ((∏ i, d n i : ℕ) : ℝ)) atTop (𝓝 (min a b))) ↔
      Tendsto (fun n => nonMonomialCount (A n)) atTop atTop) :=
  B0157.classification_limit D L k d A hd hA

theorem thm_mixed_rank_half {D : ℕ} {L : ℕ → Type u} [∀ n, Field (L n)] {k : ℕ → ℕ}
    {d : ∀ n, Fin (k n) → ℕ} {A : ∀ n i, Matrix (Fin (d n i)) (Fin (d n i)) (L n)}
    (hd : ∀ n i, 1 ≤ d n i ∧ d n i ≤ D)
    (hT : Tendsto (fun n => bernoulliAvg (1 / 2) (1 / 2)
      (fun I J => (subRank (kronProd (A n)) I J : ℝ)) / ((∏ i, d n i : ℕ) : ℝ)) atTop
      (𝓝 (1 / 2))) :
    Tendsto (fun n => nonMonomialCount (A n)) atTop atTop := by
  by_contra hM
  exact B0157.not_tendsto_half hd hM hT

theorem prop_triangular_deficit_layer (K : Type u) [Field K] (k : ℕ) (a : ℝ) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) :
    a * (1 - a) * (k.choose (k / 2) : ℝ) ≤
      a * 2 ^ k - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) :=
  (B0157.R0384 K k a ha0 ha1).1

theorem prop_triangular_deficit_rate (K : Type u) [Field K] (k : ℕ) (hk : 1 ≤ k) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a * (1 - a) / (2 * Real.sqrt ((k + 1) / 2 : ℕ)) ≤
      a - bernoulliAvg a a
        (fun I J => (subRank (kronPow !![(1 : K), 1; 0, 1] k) I J : ℝ)) / 2 ^ k :=
  (B0157.R0384 K k a ha0 ha1).2 hk

end P0024Mixed
