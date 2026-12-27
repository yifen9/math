module

public import B0133.Verify
public import P0018Explicit.Dimension
public import P0018Explicit.Pairs
public import P0018Explicit.Barrier
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace P0018Explicit

open Finset B0057 B0057.Statements B0133
open scoped BigOperators ComplexConjugate

theorem thm_explicit_field : B0133.Statements.ExplicitFailurePrimeField := B0133.R0325

theorem thm_explicit_square : B0133.Statements.ExplicitFailurePrimeSquare := B0133.R0326

theorem thm_joint_field : JointFailurePrimeField := jointFailurePrimeField

theorem thm_joint_square : JointFailurePrimeSquare := jointFailurePrimeSquare

theorem thm_dimension_field : DimensionPrimeField := dimensionPrimeField

theorem thm_dimension_square : DimensionPrimeSquare := dimensionPrimeSquare

theorem cor_explicit_field_of_joint : B0133.Statements.ExplicitFailurePrimeField := by
  intro p _ k hk
  refine ⟨(jointFailurePrimeField p k hk).1, fun M η n hT => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := (jointFailurePrimeField p k hk).2 M η n hT
  exact ⟨f, hf1, ⟨P₀, hP₀, (rpow_neg_three_halves_le_inv p).trans hcorr⟩,
    (rpow_neg_three_halves_le_inv p).trans hg, H, hH, hHp⟩

theorem cor_explicit_square_of_joint : B0133.Statements.ExplicitFailurePrimeSquare := by
  intro p _ k hk
  refine ⟨(jointFailurePrimeSquare p k hk).1, fun M η n hT => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ :=
    (jointFailurePrimeSquare p k hk).2 M η n hT
  exact ⟨f, hf1, ⟨P₀, hP₀, (rpow_neg_three_halves_le_inv p).trans hcorr⟩,
    (rpow_neg_three_halves_le_inv p).trans hg, H, hH, hHp⟩

theorem cor_dimension_field_weak : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ, (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ η * (p : ℝ) ^ n →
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
  obtain ⟨c, hc, D, h⟩ := dimensionPrimeField_exists p k hk
  refine ⟨c, hc, D, fun M η hη n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := h M η hη n hn
  exact ⟨f, hf1, ⟨P₀, hP₀, (rpow_neg_three_halves_le_inv p).trans hcorr⟩,
    (rpow_neg_three_halves_le_inv p).trans hg, H, hH, hHp⟩

theorem cor_dimension_square_weak : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ, (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ η * (p : ℝ) ^ n →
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
  obtain ⟨c, hc, D, h⟩ := dimensionPrimeSquare_exists p k hk
  refine ⟨c, hc, D, fun M η hη n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := h M η hη n hn
  exact ⟨f, hf1, ⟨P₀, hP₀, (rpow_neg_three_halves_le_inv p).trans hcorr⟩,
    (rpow_neg_three_halves_le_inv p).trans hg, H, hH, hHp⟩

theorem cor_dimension_field_log : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∀ γ : ℕ,
    (1 + 2 * cubeCorrelationConstant p k) ^ 2 ≤ 2 ^ γ → ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ,
      (((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1) : ℕ) : ℝ) +
          Real.logb p (1 / η) ≤ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ :=
  fun p _ k hk γ hγ M η hη n hn => dimensionPrimeField p k hk γ hγ M η n
    (pow_le_of_logb_le (Fact.out : p.Prime).one_lt hη hn)

theorem cor_dimension_square_log : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∀ γ : ℕ,
    (1 + 2 * cubeCorrelationConstant p k) ^ 2 ≤ 2 ^ γ → ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ,
      (((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1) : ℕ) : ℝ) +
          Real.logb p (1 / η) ≤ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ :=
  fun p _ k hk γ hγ M η hη n hn => dimensionPrimeSquare p k hk γ hγ M η n
    (pow_le_of_logb_le (Fact.out : p.Prime).one_lt hη hn)

theorem eventually_threshold (p k : ℕ) [Fact p.Prime] (M : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
          ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
        η * (p : ℝ) ^ n := by
  refine ⟨⌈((M + 2 * k + 4 + 5 * cubeParameterExponent k M : ℕ) : ℝ) +
      Real.logb p (8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) / η)⌉₊, fun n hn => ?_⟩
  exact (threshold_iff_logb p k M hη n).2 ((Nat.le_ceil _).trans (by exact_mod_cast hn))

theorem cor_admissible_eventual {p q e a b k : ℕ} [Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k) :
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod q) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod q), (1 - η) * (q : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro M η hη
  obtain ⟨n₀, hn₀⟩ := eventually_threshold p k M hη
  exact ⟨n₀, fun n hn => jointFailure_of_admissible hq he hk ha hb hab hba A M η n (hn₀ n hn)⟩

theorem cor_field_eventual : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk M η hη
  obtain ⟨n₀, hn₀⟩ := eventually_threshold p k M hη
  exact ⟨n₀, fun n hn => (jointFailurePrimeField p k hk).2 M η n (hn₀ n hn)⟩

theorem cor_square_eventual : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk M η hη
  obtain ⟨n₀, hn₀⟩ := eventually_threshold p k M hη
  exact ⟨n₀, fun n hn => (jointFailurePrimeSquare p k hk).2 M η n (hn₀ n hn)⟩

theorem cor_failureConstant_four (p k : ℕ) [Fact p.Prime] :
    1 / ((2 : ℝ) ^ (p ^ 2 + 4 * p + 2) * 4 ^ k) ≤ failureConstant p k ∧
      failureConstant p k ≤ 1 / ((2 : ℝ) ^ 5 * 4 ^ k) := by
  have e1 : (2 : ℝ) ^ (p ^ 2 + 4 * p + 2 * k + 2) = 2 ^ (p ^ 2 + 4 * p + 2) * 4 ^ k := by
    rw [show p ^ 2 + 4 * p + 2 * k + 2 = (p ^ 2 + 4 * p + 2) + 2 * k by ring, pow_add, pow_mul]
    norm_num
  have e2 : (2 : ℝ) ^ (2 * k + 5) = 2 ^ 5 * 4 ^ k := by
    rw [show 2 * k + 5 = 5 + 2 * k by ring, pow_add, pow_mul]
    norm_num
  rw [← e1, ← e2]
  exact failureConstant_bounds p k

theorem sum_append_zero_smul {q n M t : ℕ} (a : Fin M → ZMod q)
    (h : Fin (M + t) → Fin n → ZMod q) :
    ∑ j, Fin.append a (0 : Fin t → ZMod q) j • h j = ∑ i, a i • h (Fin.castAdd t i) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero]

theorem le_expect_of_append {q n M t : ℕ} [NeZero q] (f : (Fin n → ZMod q) → ℂ)
    (h : Fin (M + t) → Fin n → ZMod q) (P : (Fin n → ZMod q) → UnitAddCircle) (b : ℝ)
    (hb : ∀ F : ((Fin (M + t) → ZMod q) → ℂ) → ℂ,
      b ≤ 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖)
    (F : ((Fin M → ZMod q) → ℂ) → ℂ) :
    b ≤ 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
      F (fun a => f (x + ∑ i, a i • h (Fin.castAdd t i)))‖ := by
  have e := hb (fun T => F (fun a => T (Fin.append a 0)))
  simp only [sum_append_zero_smul] at e
  exact e

theorem split_injective {α : Type*} {M t : ℕ} :
    Function.Injective (fun h : Fin (M + t) → α =>
      ((fun i => h (Fin.castAdd t i)), (fun i => h (Fin.natAdd M i)))) := by
  intro x y hxy
  have h1 := congrArg Prod.fst hxy
  have h2 := congrArg Prod.snd hxy
  funext j
  induction j using Fin.addCases with
  | left i => exact congrFun h1 i
  | right i => exact congrFun h2 i

theorem card_le_card_image_mul {α : Type*} [Fintype α] [DecidableEq α] {M t : ℕ}
    (H : Finset (Fin (M + t) → α)) :
    H.card ≤ (H.image fun h i => h (Fin.castAdd t i)).card * Fintype.card α ^ t := by
  calc H.card = (H.image fun h : Fin (M + t) → α =>
          ((fun i => h (Fin.castAdd t i)), (fun i => h (Fin.natAdd M i)))).card :=
        (Finset.card_image_of_injective H split_injective).symm
    _ ≤ ((H.image fun h i => h (Fin.castAdd t i)) ×ˢ (univ : Finset (Fin t → α))).card := by
        refine Finset.card_le_card ?_
        intro z hz
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨h, hh, rfl⟩, Finset.mem_univ _⟩
    _ = _ := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

theorem card_image_ge {α : Type*} [Fintype α] [DecidableEq α] {M t : ℕ}
    (hα : 0 < Fintype.card α) (H : Finset (Fin (M + t) → α)) (η : ℝ)
    (hH : (1 - η) * (Fintype.card α : ℝ) ^ (M + t) ≤ H.card) :
    (1 - η) * (Fintype.card α : ℝ) ^ M ≤ (H.image fun h i => h (Fin.castAdd t i)).card := by
  have hle : (H.card : ℝ) ≤
      (H.image fun h i => h (Fin.castAdd t i)).card * (Fintype.card α : ℝ) ^ t := by
    exact_mod_cast card_le_card_image_mul H
  have hα' : (0 : ℝ) < Fintype.card α := by exact_mod_cast hα
  have hX : (0 : ℝ) < (Fintype.card α : ℝ) ^ t := pow_pos hα' t
  have key : (1 - η) * (Fintype.card α : ℝ) ^ M * (Fintype.card α : ℝ) ^ t ≤
      (H.image fun h i => h (Fin.castAdd t i)).card * (Fintype.card α : ℝ) ^ t :=
    calc (1 - η) * (Fintype.card α : ℝ) ^ M * (Fintype.card α : ℝ) ^ t =
          (1 - η) * (Fintype.card α : ℝ) ^ (M + t) := by ring
      _ ≤ H.card := hH
      _ ≤ _ := hle
  by_contra hcon
  have hlt := mul_lt_mul_of_pos_right (not_le.1 hcon) hX
  linarith

theorem cor_field_phase : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∀ (M : ℕ) (η : ℝ) (n : ℕ),
    8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      η * (p : ℝ) ^ n →
    ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧ 1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
      ∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
        1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
          (p ≤ M → ∀ h ∈ H, ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / p ≤
            𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk M η n hT
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ := (jointFailurePrimeField p k hk).2 M η n hT
  exact ⟨f, hf1, hg, P₀, hP₀, hcorr, H, hH, hHp, fun hpM h hh F =>
    hHp h hh p (Fact.out : p.Prime).one_lt.le hpM P₀ hP₀ hcorr F⟩

theorem cor_square_phase : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∀ (M : ℕ) (η : ℝ) (n : ℕ),
    8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      η * (p : ℝ) ^ n →
    ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧ 1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
      ∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
        1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
          (p ≤ M → ∀ h ∈ H, ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / p ≤
            𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk M η n hT
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ :=
    (jointFailurePrimeSquare p k hk).2 M η n hT
  exact ⟨f, hf1, hg, P₀, hP₀, hcorr, H, hH, hHp, fun hpM h hh F =>
    hHp h hh p (Fact.out : p.Prime).one_lt.le hpM P₀ hP₀ hcorr F⟩

theorem cor_field_phase_all : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    ∀ (M : ℕ) (η : ℝ) (n : ℕ),
    8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * (((M + (p - M) : ℕ) : ℝ) + 1) ^ 2 *
        ((M + (p - M) + 2 * k + 4 : ℕ) : ℝ) *
        (p : ℝ) ^ (M + (p - M) + 2 * k + 4 + 5 * cubeParameterExponent k (M + (p - M))) ≤
      η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧ 1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
          ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
            (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
              ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
                1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
                ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / m ≤
                  𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
            (∀ h ∈ H, ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ,
              failureConstant p k / p ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk M η n hT
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ :=
    (jointFailurePrimeField p k hk).2 (M + (p - M)) η n hT
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have e : ∀ L : ℕ, (Fintype.card (Fin n → ZMod p) : ℝ) ^ L = (p : ℝ) ^ (n * L) := by
    intro L
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [pow_mul]
  have hα : 0 < Fintype.card (Fin n → ZMod p) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos hp0 n
  refine ⟨f, hf1, hg, P₀, hP₀, hcorr, H.image fun h i => h (Fin.castAdd (p - M) i), ?_, ?_, ?_⟩
  · have hc := card_image_ge hα H η (by rw [e]; exact hH)
    rw [e] at hc
    exact hc
  · intro h' hh' m hm1 hmM P hP hcm F
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact le_expect_of_append f h P _
      (fun F' => hHp h hh m hm1 (by omega) P hP hcm F') F
  · intro h' hh' F
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact le_expect_of_append f h P₀ _
      (fun F' => hHp h hh p (Fact.out : p.Prime).one_lt.le (by omega) P₀ hP₀ hcorr F') F

theorem cor_square_phase_all : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ∀ (M : ℕ) (η : ℝ) (n : ℕ),
    8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * (((M + (p - M) : ℕ) : ℝ) + 1) ^ 2 *
        ((M + (p - M) + 2 * k + 4 : ℕ) : ℝ) *
        (p : ℝ) ^ (M + (p - M) + 2 * k + 4 + 5 * cubeParameterExponent k (M + (p - M))) ≤
      η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧ 1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
          ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)),
            (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
            (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
              ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
                1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
                ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / m ≤
                  𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
            (∀ h ∈ H, ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ,
              failureConstant p k / p ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) := by
  intro p _ k hk M η n hT
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ :=
    (jointFailurePrimeSquare p k hk).2 (M + (p - M)) η n hT
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have e : ∀ L : ℕ, (Fintype.card (Fin n → ZMod (p ^ 2)) : ℝ) ^ L = (p : ℝ) ^ (2 * n * L) := by
    intro L
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_assoc]
  have hα : 0 < Fintype.card (Fin n → ZMod (p ^ 2)) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    exact pow_pos (pow_pos hp0 2) n
  refine ⟨f, hf1, hg, P₀, hP₀, hcorr, H.image fun h i => h (Fin.castAdd (p - M) i), ?_, ?_, ?_⟩
  · have hc := card_image_ge hα H η (by rw [e]; exact hH)
    rw [e] at hc
    exact hc
  · intro h' hh' m hm1 hmM P hP hcm F
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact le_expect_of_append f h P _
      (fun F' => hHp h hh m hm1 (by omega) P hP hcm F') F
  · intro h' hh' F
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact le_expect_of_append f h P₀ _
      (fun F' => hHp h hh p (Fact.out : p.Prime).one_lt.le (by omega) P₀ hP₀ hcorr F') F

theorem cor_strong_inverse_field : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    (∀ m : ℕ, 0 < failureConstant p k / (2 * ((m : ℝ) + 1))) ∧
    StrictAnti (fun m : ℕ => failureConstant p k / (2 * ((m : ℝ) + 1))) ∧
      ∀ M n : ℕ, 8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
          ((M + 2 * k + 4 : ℕ) : ℝ) *
          (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
          1 / 4 * (p : ℝ) ^ n → ∃ f : (Fin n → ZMod p) → Metric.closedBall (0 : ℂ) 1,
        1 / (p : ℝ) ≤ gowersNorm (k + 1) (fun x => (f x : ℂ)) ∧
        ∀ H : Finset (Fin M → Fin n → ZMod p),
          (∀ h ∈ H, ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
            ∃ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P ∧
              1 / (m : ℝ) ≤ ‖𝔼 x, (f x : ℂ) * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
              ∃ F : ((Fin M → ZMod p) → Metric.closedBall (0 : ℂ) 1) → ℂ,
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ ≤
                  failureConstant p k / (2 * ((m : ℝ) + 1))) →
          (H.card : ℝ) ≤ (p : ℝ) ^ (n * M) / 4 ∧ (H.card : ℝ) < (p : ℝ) ^ (n * M) / 2 := by
  intro p _ k hk
  have hc : 0 < failureConstant p k := failureConstant_pos p k
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun m => div_pos hc (by positivity), fun a b hab => ?_, fun M n₀ hT => ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    show failureConstant p k / (2 * ((b : ℝ) + 1)) <
      failureConstant p k / (2 * ((a : ℝ) + 1))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc (sub_pos.2 hab')]
  obtain ⟨f, hf, -, hgow, H, hH, hHc⟩ := (jointFailurePrimeField p k hk).2 M (1 / 4) n₀ hT
  set g : (Fin n₀ → ZMod p) → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨f x, mem_closedBall_zero_iff.2 (hf x).le⟩
  refine ⟨g, hgow, fun H' hH' => ?_⟩
  have hdisj : Disjoint H H' := by
    refine Finset.disjoint_left.2 fun h hh hh' => ?_
    obtain ⟨m, hm1, hmM, P, hP, hcorr, F, hF⟩ := hH' h hh'
    classical
    let G : ((Fin M → ZMod p) → ℂ) → ℂ := fun z =>
      if hz : ∀ a, z a ∈ Metric.closedBall (0 : ℂ) 1 then F (fun a => ⟨z a, hz a⟩) else 0
    have hG : ∀ x, G (fun a => f (x + ∑ i, a i • h i)) = F (fun a => g (x + ∑ i, a i • h i)) :=
      fun x => by
        simp only [G]
        split_ifs with hz
        · rfl
        · exact absurd (fun (a : Fin M → ZMod p) => (g (x + ∑ i, a i • h i)).2) hz
    have h1 := hHc h hh m hm1 hmM P hP hcorr G
    have h2 : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - G (fun a => f (x + ∑ i, a i • h i))‖ =
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ := by
      simp only [hG]
    have hF' : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ ≤
        failureConstant p k / (2 * ((m : ℝ) + 1)) := hF
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hlt : failureConstant p k / (2 * ((m : ℝ) + 1)) < failureConstant p k / m := by
      rw [div_lt_div_iff₀ (by positivity) hm]
      nlinarith [mul_pos hc hm]
    linarith [h1, h2, hF', hlt]
  have hcard : (univ : Finset (Fin M → Fin n₀ → ZMod p)).card = p ^ (n₀ * M) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul]
  have hsum : H.card + H'.card ≤ p ^ (n₀ * M) := by
    rw [← hcard, ← Finset.card_union_add_card_inter, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
      Finset.card_empty, add_zero]
    exact Finset.card_le_univ _
  have hsumR : (H.card : ℝ) + H'.card ≤ (p : ℝ) ^ (n₀ * M) := by exact_mod_cast hsum
  have hpos : (0 : ℝ) < (p : ℝ) ^ (n₀ * M) := pow_pos hp _
  constructor <;> linarith [hH, hsumR, hpos]

theorem cor_strong_inverse_square : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    (∀ m : ℕ, 0 < failureConstant p k / (2 * ((m : ℝ) + 1))) ∧
    StrictAnti (fun m : ℕ => failureConstant p k / (2 * ((m : ℝ) + 1))) ∧
      ∀ M n : ℕ, 8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
          ((M + 2 * k + 4 : ℕ) : ℝ) *
          (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
          1 / 4 * (p : ℝ) ^ n → ∃ f : (Fin n → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1,
        1 / (p : ℝ) ≤ gowersNorm (k + 1) (fun x => (f x : ℂ)) ∧
        ∀ H : Finset (Fin M → Fin n → ZMod (p ^ 2)),
          (∀ h ∈ H, ∃ m : ℕ, 1 ≤ m ∧ m ≤ M ∧
            ∃ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P ∧
              1 / (m : ℝ) ≤ ‖𝔼 x, (f x : ℂ) * conj (AddCircle.toCircle (P x) : ℂ)‖ ∧
              ∃ F : ((Fin M → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1) → ℂ,
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ ≤
                  failureConstant p k / (2 * ((m : ℝ) + 1))) →
          (H.card : ℝ) ≤ (p : ℝ) ^ (2 * n * M) / 4 ∧ (H.card : ℝ) < (p : ℝ) ^ (2 * n * M) / 2 := by
  intro p _ k hk
  have hc : 0 < failureConstant p k := failureConstant_pos p k
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun m => div_pos hc (by positivity), fun a b hab => ?_, fun M n₀ hT => ?_⟩
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    show failureConstant p k / (2 * ((b : ℝ) + 1)) <
      failureConstant p k / (2 * ((a : ℝ) + 1))
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hc (sub_pos.2 hab')]
  obtain ⟨f, hf, -, hgow, H, hH, hHc⟩ := (jointFailurePrimeSquare p k hk).2 M (1 / 4) n₀ hT
  set g : (Fin n₀ → ZMod (p ^ 2)) → Metric.closedBall (0 : ℂ) 1 :=
    fun x => ⟨f x, mem_closedBall_zero_iff.2 (hf x).le⟩
  refine ⟨g, hgow, fun H' hH' => ?_⟩
  have hdisj : Disjoint H H' := by
    refine Finset.disjoint_left.2 fun h hh hh' => ?_
    obtain ⟨m, hm1, hmM, P, hP, hcorr, F, hF⟩ := hH' h hh'
    classical
    let G : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ := fun z =>
      if hz : ∀ a, z a ∈ Metric.closedBall (0 : ℂ) 1 then F (fun a => ⟨z a, hz a⟩) else 0
    have hG : ∀ x, G (fun a => f (x + ∑ i, a i • h i)) = F (fun a => g (x + ∑ i, a i • h i)) :=
      fun x => by
        simp only [G]
        split_ifs with hz
        · rfl
        · exact absurd (fun (a : Fin M → ZMod (p ^ 2)) => (g (x + ∑ i, a i • h i)).2) hz
    have h1 := hHc h hh m hm1 hmM P hP hcorr G
    have h2 : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - G (fun a => f (x + ∑ i, a i • h i))‖ =
        𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ := by
      simp only [hG]
    have hF' : 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => g (x + ∑ i, a i • h i))‖ ≤
        failureConstant p k / (2 * ((m : ℝ) + 1)) := hF
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
    have hlt : failureConstant p k / (2 * ((m : ℝ) + 1)) < failureConstant p k / m := by
      rw [div_lt_div_iff₀ (by positivity) hm]
      nlinarith [mul_pos hc hm]
    linarith [h1, h2, hF', hlt]
  have hcard : (univ : Finset (Fin M → Fin n₀ → ZMod (p ^ 2))).card = p ^ (2 * n₀ * M) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_fin, ← pow_mul, ← pow_mul, mul_assoc]
  have hsum : H.card + H'.card ≤ p ^ (2 * n₀ * M) := by
    rw [← hcard, ← Finset.card_union_add_card_inter, Finset.disjoint_iff_inter_eq_empty.1 hdisj,
      Finset.card_empty, add_zero]
    exact Finset.card_le_univ _
  have hsumR : (H.card : ℝ) + H'.card ≤ (p : ℝ) ^ (2 * n₀ * M) := by exact_mod_cast hsum
  have hpos : (0 : ℝ) < (p : ℝ) ^ (2 * n₀ * M) := pow_pos hp _
  constructor <;> linarith [hH, hsumR, hpos]

theorem ceil_rpow_pos {p : ℕ} (hp : 0 < p) : 0 < ⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊ :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by exact_mod_cast hp) _)

theorem one_div_ceil_rpow_le {p : ℕ} (hp : 0 < p) :
    1 / (⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) ≤ (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have h0 : 0 < (p : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp) _
  rw [Real.rpow_neg (Nat.cast_nonneg p), ← one_div]
  exact one_div_le_one_div_of_le h0 (Nat.le_ceil _)

theorem cor_explicit_field_phase : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    ∀ (M : ℕ) (η : ℝ) (n : ℕ),
    8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      η * (p : ℝ) ^ n → ⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊ ≤ M →
    ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
      (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
      ∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
          ∀ h ∈ H, ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ,
            failureConstant p k / (⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk M η n hT hM
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨f, hf, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHc⟩ := (B0133.R0325 p k hk).2 M η n hT
  exact ⟨f, hf, hg, P₀, hP₀, hcorr, H, hH, hHc, fun h hh F =>
    hHc h hh _ (Nat.one_le_iff_ne_zero.2 (ceil_rpow_pos hp).ne') hM P₀ hP₀
      ((one_div_ceil_rpow_le hp).trans hcorr) F⟩

theorem cor_explicit_square_phase : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ∀ (M : ℕ) (η : ℝ) (n : ℕ),
    8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      η * (p : ℝ) ^ n → ⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊ ≤ M →
    ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
      (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
      ∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖ ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          (∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖) ∧
          ∀ h ∈ H, ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ,
            failureConstant p k / (⌈(p : ℝ) ^ (3 / 2 : ℝ)⌉₊ : ℝ) ≤
              𝔼 x, ‖(AddCircle.toCircle (P₀ x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk M η n hT hM
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨f, hf, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHc⟩ := (B0133.R0326 p k hk).2 M η n hT
  exact ⟨f, hf, hg, P₀, hP₀, hcorr, H, hH, hHc, fun h hh F =>
    hHc h hh _ (Nat.one_le_iff_ne_zero.2 (ceil_rpow_pos hp).ne') hM P₀ hP₀
      ((one_div_ceil_rpow_le hp).trans hcorr) F⟩

noncomputable def binomialSum (p : ℕ) : ℝ :=
  ∑ i ∈ Ico 1 p, ((p.choose i / p : ℕ) : ℝ) * 2 ^ (i - 1)

noncomputable def correlationCore (p : ℕ) : ℝ :=
  (p : ℝ) * (2 ^ p * (1 + (binomialRecurrence p 1 : ℝ) * binomialSum p) +
    2 * (p : ℝ) * ((p : ℝ) - 1))

theorem cor_cubeCorrelationConstant_eq (p k : ℕ) (hk : 1 ≤ k) :
    cubeCorrelationConstant p k = 2 ^ (k - 1) * correlationCore p := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [cubeCorrelationConstant, correlationCore, binomialSum, Nat.add_sub_cancel]
  ring

theorem cor_failureConstant_eq (p k : ℕ) [hp : Fact p.Prime] :
    failureConstant p k = 1 / (4 + 2 ^ (2 * k + 2) * correlationCore p) := by
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  rw [failureConstant, two_mul_denominator_eq, correlationCore, binomialSum]
  push_cast [Nat.cast_sub hp1]
  ring

theorem cor_two_mul_S (p : ℕ) [hp : Fact p.Prime] :
    2 * (p : ℝ) * binomialSum p = 3 ^ p - 2 ^ p - 1 := by
  have hterm : ∀ i ∈ Ico 1 p, 2 * (p : ℝ) * (((p.choose i / p : ℕ) : ℝ) * 2 ^ (i - 1)) =
      (p.choose i : ℝ) * 2 ^ i := by
    intro i hi
    obtain ⟨h1, h2⟩ := mem_Ico.1 hi
    have hdvd : p ∣ p.choose i := hp.out.dvd_choose_self (by omega) h2
    have e1 : ((p.choose i / p : ℕ) : ℝ) * p = p.choose i := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have e2 : (2 : ℝ) ^ i = 2 * 2 ^ (i - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [e2, ← e1]
    ring
  have h3 : (3 : ℝ) ^ p = ∑ i ∈ range (p + 1), (p.choose i : ℝ) * 2 ^ i := by
    have h := add_pow (2 : ℝ) 1 p
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at h
    rw [h]
    refine sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, mul_comm]
  rw [binomialSum, mul_sum, sum_congr rfl hterm, h3, sum_range_succ, range_eq_Ico,
    sum_eq_sum_Ico_succ_bot hp.out.pos]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, zero_add]
  ring

theorem correlationCore_pos (p : ℕ) [hp : Fact p.Prime] : 0 < correlationCore p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hS : 0 ≤ binomialSum p := sum_nonneg fun i _ => by positivity
  have h1 : 0 < (2 : ℝ) ^ p * (1 + (binomialRecurrence p 1 : ℝ) * binomialSum p) := by
    have : 0 ≤ (binomialRecurrence p 1 : ℝ) * binomialSum p := mul_nonneg (by positivity) hS
    have h2p : (0 : ℝ) < 2 ^ p := by positivity
    exact mul_pos h2p (by linarith)
  have h2 : 0 ≤ 2 * (p : ℝ) * ((p : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
  unfold correlationCore
  exact mul_pos (by linarith) (by linarith)

theorem cor_failureConstant_tendsto (p : ℕ) [Fact p.Prime] :
    Filter.Tendsto (fun k : ℕ => (4 : ℝ) ^ k * failureConstant p k) Filter.atTop
      (nhds (1 / (4 * correlationCore p))) := by
  have hJ := correlationCore_pos p
  have h0 : Filter.Tendsto (fun k : ℕ => ((1 : ℝ) / 4) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Filter.Tendsto (fun k : ℕ => 1 / (4 * ((1 : ℝ) / 4) ^ k + 4 * correlationCore p))
      Filter.atTop (nhds (1 / (4 * 0 + 4 * correlationCore p))) :=
    Filter.Tendsto.div tendsto_const_nhds ((h0.const_mul 4).add_const _)
      (by have : (0 : ℝ) < 4 * 0 + 4 * correlationCore p := by linarith
          exact this.ne')
  rw [mul_zero, zero_add] at h1
  refine Filter.Tendsto.congr (fun k => ?_) h1
  have hx : (0 : ℝ) < 4 ^ k := by positivity
  have e : (2 : ℝ) ^ (2 * k + 2) = 4 * 4 ^ k := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring
  have hd1 : (4 : ℝ) + 4 * 4 ^ k * correlationCore p ≠ 0 := by
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hx) hJ
    have h' : (0 : ℝ) < 4 + 4 * 4 ^ k * correlationCore p := by linarith
    exact h'.ne'
  have hd2 : (4 : ℝ) * (1 / 4 ^ k) + 4 * correlationCore p ≠ 0 := by
    have : (0 : ℝ) < 1 / 4 ^ k := by positivity
    have h' : (0 : ℝ) < 4 * (1 / 4 ^ k) + 4 * correlationCore p := by linarith
    exact h'.ne'
  rw [cor_failureConstant_eq, e, one_div_pow]
  field_simp

theorem cor_failureConstant_two (k : ℕ) : failureConstant 2 k = 1 / (4 + 96 * 4 ^ k) := by
  have hB : binomialRecurrence 2 1 = 1 := by
    rw [binomialRecurrence_of_lt (show 1 < 2 by norm_num)]
    simp
  have hS : ∑ i ∈ Ico 1 2, ((Nat.choose 2 i / 2 : ℕ) : ℝ) * 2 ^ (i - 1) = 1 := by
    rw [show Ico (1 : ℕ) 2 = {1} from Nat.Ico_succ_singleton 1, sum_singleton]
    simp
  rw [failureConstant, cubeCorrelationConstant, hB, hS,
    show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]]
  push_cast
  congr 1
  ring

end P0018Explicit
