module

public import P0018Dimension.Theorems

@[expose] public section

namespace P0018Dimension

open B0057 B0057.Statements Finset B0115 B0115.Statements
open scoped BigOperators ComplexConjugate Classical

theorem le_of_translateRecovery {p q a b k n M : ℕ} [Fact p.Prime] [NeZero q]
    (A : B0057.AdmissibleFamily p q a b k) {V : (Fin n → ZMod q) → ResidueTriple p}
    (hV : V ∈ A.family.carrier n) {h : Fin M → Fin n → ZMod q} {C ε : ℝ}
    (hR : TranslateRecovery (fun x => (AddCircle.toCircle (B0057.phase p (V x)) : ℂ)) h)
    (hA : TranslateApproximation k C ε
      (fun x => (AddCircle.toCircle (B0057.phase p (V x)) : ℂ)) h) :
    (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ε := by
  have key : ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
      ‖𝔼 x, (AddCircle.toCircle (B0057.phase p (V x)) : ℂ) *
        conj (AddCircle.toCircle (P x) : ℂ)‖ ≤ ε := by
    intro P hP
    obtain ⟨F, hF⟩ := hR P
    have hle := hA P hP F
    simp only [hF, sub_self, norm_zero, Finset.expect_const_zero, mul_zero, zero_add] at hle
    exact hle
  obtain ⟨ξ, η, hcorr⟩ := B0057.exists_correlation V
  exact hcorr.trans (key _ (A.isNonclassicalPoly_correlation hV ξ η))

theorem rpow_neg_div_four_lt {p n : ℕ} (hp : 1 < p) (hn : 7 ≤ n) :
    (p : ℝ) ^ (-(n : ℝ) / 4) < (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)

theorem cor_recovery_fails_field :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c₀ : ℝ, 0 < c₀ ∧
      ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n → (M : ℝ) ≤ c₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) →
        (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
          fun Th => TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
        (p : ℝ) ^ (-(n : ℝ) / 4) * ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M)) := by
  intro p _ k hk
  obtain ⟨_C, c₀, _C₀, -, hc₀, -, n₁, h⟩ := thm_recovery_field p k hk
  refine ⟨c₀, hc₀, max n₁ 7, fun n M hn hM =>
    le_trans ?_ ((h n M (le_of_max_le_left hn)).1 hM)⟩
  refine Nat.cast_le.2 (card_le_card fun Th hTh => ?_)
  rw [mem_filter] at hTh ⊢
  refine ⟨hTh.1, fun hA => ?_⟩
  have hV := (B0115.mem_primeFieldTriples_iff k n Th.1).1 (mem_product.1 hTh.1).1
  have hle := le_of_translateRecovery (B0115.PrimeField.polynomialAdmissible (p := p) k hk)
    hV hTh.2 hA
  exact absurd hle
    (not_le.2 (rpow_neg_div_four_lt (Fact.out : p.Prime).one_lt (le_of_max_le_right hn)))

theorem cor_recovery_fails_square :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c₀ : ℝ, 0 < c₀ ∧
      ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n → (M : ℝ) ≤ c₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) →
        (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
          fun Th => TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
        (p : ℝ) ^ (-(n : ℝ) / 4) *
          ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M)) := by
  intro p _ k hk
  obtain ⟨_C, c₀, -, hc₀, n₁, h⟩ := cor_barrier_square p k hk
  refine ⟨c₀, hc₀, max n₁ 7, fun n M hn hM =>
    le_trans ?_ (h n M (le_of_max_le_left hn) hM)⟩
  refine Nat.cast_le.2 (card_le_card fun Th hTh => ?_)
  rw [mem_filter] at hTh ⊢
  refine ⟨hTh.1, fun hA => ?_⟩
  have hV := (B0115.mem_primeSquareTriples_iff k n Th.1).1 (mem_product.1 hTh.1).1
  have hle := le_of_translateRecovery (B0057.PrimeSquare.admissible (p := p) k hk)
    hV hTh.2 hA
  exact absurd hle
    (not_le.2 (rpow_neg_div_four_lt (Fact.out : p.Prime).one_lt (le_of_max_le_right hn)))

end P0018Dimension
