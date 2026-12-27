module

public import B0115.Verify
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace P0018Dimension

open B0057 B0057.Statements Finset B0115 B0115.Statements
open scoped BigOperators ComplexConjugate Classical

theorem thm_dimension_field : B0115.Statements.QuantitativeStrongInverseFailsPrimeField :=
  B0115.R0271

theorem thm_dimension_square : B0115.Statements.QuantitativeStrongInverseFailsPrimeSquare :=
  B0115.R0272

theorem thm_random_field : B0115.Statements.RandomTranslatesPrimeField := B0115.R0273

theorem thm_random_square : B0115.Statements.RandomTranslatesPrimeSquare := B0115.R0274

theorem thm_recovery_field :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ C c₀ C₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n →
        ((M : ℝ) ≤ c₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) →
          (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
            fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
              (tripleFunction p Th.1) Th.2).card : ℝ) ≤
          (p : ℝ) ^ (-(n : ℝ) / 4) * ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M))) ∧
        (C₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤ M →
          (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
            fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
          (p : ℝ) ^ (-(n : ℝ) / 4) * ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M))) :=
  B0115.translateThresholdPrimeField

theorem thm_recovery_square :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 3 ≤ k → ∃ C c₀ C₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ 0 < C₀ ∧
      ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n →
        ((M : ℝ) ≤ c₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) →
          (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
            fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
              (tripleFunction p Th.1) Th.2).card : ℝ) ≤
          (p : ℝ) ^ (-(n : ℝ) / 4) *
            ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M))) ∧
        (C₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) ≤ M →
          (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
            fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
          (p : ℝ) ^ (-(n : ℝ) / 4) *
            ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M))) :=
  B0115.translateThresholdPrimeSquare

theorem cor_barrier_square :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧
      ∃ n₁ : ℕ, ∀ n M : ℕ, n₁ ≤ n → (M : ℝ) ≤ c₀ * (n : ℝ) ^ (1 / ((k - 1 : ℕ) : ℝ)) →
        (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
          fun Th => ¬ TranslateApproximation k C ((p : ℝ) ^ (-(n : ℝ) / 4))
            (tripleFunction p Th.1) Th.2).card : ℝ) ≤
        (p : ℝ) ^ (-(n : ℝ) / 4) *
          ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M)) := by
  intro p _ k hk
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨C, hC, D, hlow⟩ := translateBoundPrimeSquare p k hk
  obtain ⟨c₀, hc₀, n₁, hn₁⟩ := exists_lower_threshold (k := k) hk D
  refine ⟨C, c₀, hC, hc₀, n₁, fun n M hn hM => ?_⟩
  refine (hlow M n).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact pow_mul_rpow_neg_le hp1 (hn₁ n M hn hM)

theorem pow_le_of_logb_le {p X n : ℕ} (hp : 1 < p) {η : ℝ} (hη : 0 < η)
    (hn : (X : ℝ) + Real.logb p (1 / η) ≤ n) : (p : ℝ) ^ X ≤ η * (p : ℝ) ^ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  rw [one_div, Real.logb_inv] at hn
  have key : (p : ℝ) ^ ((X : ℝ) - n) ≤ η :=
    calc (p : ℝ) ^ ((X : ℝ) - n) ≤ (p : ℝ) ^ (Real.logb p η) :=
          Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
      _ = η := Real.rpow_logb hp0 hp1.ne' hη
  calc (p : ℝ) ^ X = (p : ℝ) ^ ((X : ℝ) - n) * (p : ℝ) ^ n := by
        rw [Real.rpow_sub hp0, Real.rpow_natCast, Real.rpow_natCast,
          div_mul_cancel₀ _ (pow_ne_zero n hp0.ne')]
    _ ≤ η * (p : ℝ) ^ n := mul_le_mul_of_nonneg_right key (by positivity)

theorem cor_dimension_field_log :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
      ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ,
        ((D * (M + 1) ^ (k - 1) : ℕ) : ℝ) + Real.logb p (1 / η) ≤ n →
        ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
          (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
            (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
          ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
            ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
              ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
                1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
                ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / m ≤
                  𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk
  obtain ⟨c, hc, D, h⟩ := B0115.R0271 p k hk
  exact ⟨c, hc, D, fun M η hη n hn =>
    h M η hη n (pow_le_of_logb_le (Fact.out : p.Prime).one_lt hη hn)⟩

theorem cor_dimension_square_log :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
      ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ,
        ((D * (M + 1) ^ (k - 1) : ℕ) : ℝ) + Real.logb p (1 / η) ≤ n →
        ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
          (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
            (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
          ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
            ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
              ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
                1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
                ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
                  𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk
  obtain ⟨c, hc, D, h⟩ := B0115.R0272 p k hk
  exact ⟨c, hc, D, fun M η hη n hn =>
    h M η hη n (pow_le_of_logb_le (Fact.out : p.Prime).one_lt hη hn)⟩

theorem cor_field_of_dimension (h : B0115.Statements.QuantitativeStrongInverseFailsPrimeField) :
    B0057.Statements.StrongInverseFailsPrimeField := by
  intro p _ k hk
  obtain ⟨c, hc, D, hD⟩ := h p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ (D * (M + 1) ^ (k - 1)) / η) hp1
  rw [div_lt_iff₀ hη] at hn₀
  refine ⟨n₀, fun n hn => hD M η hη n ?_⟩
  calc (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ (p : ℝ) ^ n₀ * η := hn₀.le
    _ ≤ (p : ℝ) ^ n * η := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1.le hn) hη.le
    _ = η * (p : ℝ) ^ n := mul_comm _ _

theorem cor_square_of_dimension (h : B0115.Statements.QuantitativeStrongInverseFailsPrimeSquare) :
    B0057.Statements.StrongInverseFailsPrimeSquare := by
  intro p _ k hk
  obtain ⟨c, hc, D, hD⟩ := h p k hk
  refine ⟨c, hc, fun M η hη => ?_⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨n₀, hn₀⟩ := pow_unbounded_of_one_lt ((p : ℝ) ^ (D * (M + 1) ^ (k - 1)) / η) hp1
  rw [div_lt_iff₀ hη] at hn₀
  refine ⟨n₀, fun n hn => hD M η hη n ?_⟩
  calc (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ (p : ℝ) ^ n₀ * η := hn₀.le
    _ ≤ (p : ℝ) ^ n * η := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hp1.le hn) hη.le
    _ = η * (p : ℝ) ^ n := mul_comm _ _

theorem cor_recovery_field :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → ∀ M₀ M n : ℕ, M₀ ≤ M →
      (((primeFieldTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod p))).filter
        fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
      ((M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n +
          (p : ℝ) ^ (2 * n) / (p : ℝ) ^ ((M₀ - 1).choose (k - 1))) *
        ((primeFieldTriples p k n).card * (p : ℝ) ^ (n * M)) := by
  intro p _ k hk M₀ M n hM
  have h := B0115.card_not_translateRecovery_le (B0115.PrimeField.polynomialFamily p k)
    (e := 1) (k := k) (pow_one p).symm (dvd_refl p) hk {1} (n := n) hM
    B0115.PrimeField.exists_smul_reduceVector_ne_zero
    (B0115.PrimeField.exists_productFunction k)
  calc _ = ((univ.filter fun Vh : (B0115.PrimeField.polynomialFamily p k).carrier n ×
          (Fin M → Fin n → ZMod p) => ¬ TranslateRecovery (fun x => (AddCircle.toCircle
            (phase p ((Vh.1 : (Fin n → ZMod p) → ResidueTriple p) x)) : ℂ)) Vh.2).card : ℝ) :=
        congrArg Nat.cast (B0115.card_filter_eq_card_filter_of_mem_iff _ _
          (B0115.mem_primeFieldTriples_iff k n) _ _ fun _ _ => Iff.rfl)
    _ ≤ _ := h
    _ = _ := by
        rw [B0115.card_eq_card_of_mem_iff _ _ (B0115.mem_primeFieldTriples_iff k n),
          B0115.card_fun_fun]

theorem cor_recovery_square :
    ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 1 ≤ k → ∀ M₀ M n : ℕ, M₀ ≤ M →
      (((primeSquareTriples p k n ×ˢ (univ : Finset (Fin M → Fin n → ZMod (p ^ 2)))).filter
        fun Th => ¬ TranslateRecovery (tripleFunction p Th.1) Th.2).card : ℝ) ≤
      ((M₀ : ℝ) * (p : ℝ) ^ M₀ / (p : ℝ) ^ n +
          (p : ℝ) ^ (4 * n) / (p : ℝ) ^ ((M₀ - 1).choose (k - 1))) *
        ((primeSquareTriples p k n).card * (p : ℝ) ^ (2 * n * M)) := by
  intro p _ k hk M₀ M n hM
  have h := B0115.card_not_translateRecovery_le (B0057.PrimeSquare.family p k) (e := 2)
    (k := k) rfl (dvd_pow_self p two_ne_zero) hk {c : ZMod (p ^ 2) | c = 1 ∨ c = p} (n := n) hM
    B0115.PrimeSquare.exists_smul_reduceVector_ne_zero
    (B0115.PrimeSquare.exists_productFunction k)
  calc _ = ((univ.filter fun Vh : (B0057.PrimeSquare.family p k).carrier n ×
          (Fin M → Fin n → ZMod (p ^ 2)) => ¬ TranslateRecovery (fun x => (AddCircle.toCircle
            (phase p ((Vh.1 : (Fin n → ZMod (p ^ 2)) → ResidueTriple p) x)) : ℂ)) Vh.2).card :
              ℝ) :=
        congrArg Nat.cast (B0115.card_filter_eq_card_filter_of_mem_iff _ _
          (B0115.mem_primeSquareTriples_iff k n) _ _ fun _ _ => Iff.rfl)
    _ ≤ _ := h
    _ = _ := by
        rw [B0115.card_eq_card_of_mem_iff _ _ (B0115.mem_primeSquareTriples_iff k n),
          B0115.card_fun_fun_sq, Nat.cast_pow, ← pow_mul, show 2 * (2 * n) = 4 * n by ring]

end P0018Dimension
