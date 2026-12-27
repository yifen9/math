module

public import P0018Explicit.Joint
public import P0018Explicit.PolynomialFamily

@[expose] public section

namespace P0018Explicit

open Finset B0057 B0057.Statements B0133
open scoped BigOperators ComplexConjugate

theorem jointDimension_of_admissible {p q e a b k : ℕ} [Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k)
    (γ : ℕ) (hγ : (1 + 2 * cubeCorrelationConstant p k) ^ 2 ≤ 2 ^ γ) (M : ℕ) (η : ℝ) (n : ℕ)
    (hn : (p : ℝ) ^ ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1)) ≤
      η * (p : ℝ) ^ n) :
    ∃ f : (Fin n → ZMod q) → ℂ, (∀ x, ‖f x‖ = 1) ∧
      (∃ P₀ : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
        1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
      1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
      ∃ H : Finset (Fin M → Fin n → ZMod q), (1 - η) * (q : ℝ) ^ (n * M) ≤ H.card ∧
        ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
          ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
            1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
            ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ, failureConstant p k / m ≤
              𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ :=
  jointFailure_of_admissible hq he (by omega) ha hb hab hba A M η n
    ((threshold_pow p k hk _ γ hγ M).trans hn)

def DimensionPrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k → ∀ γ : ℕ,
    (1 + 2 * cubeCorrelationConstant p k) ^ 2 ≤ 2 ^ γ → ∀ (M : ℕ) (η : ℝ) (n : ℕ),
      (p : ℝ) ^ ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1)) ≤
        η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

def DimensionPrimeSquare : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k → ∀ γ : ℕ,
    (1 + 2 * cubeCorrelationConstant p k) ^ 2 ≤ 2 ^ γ → ∀ (M : ℕ) (η : ℝ) (n : ℕ),
      (p : ℝ) ^ ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1)) ≤
        η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, failureConstant p k / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖

theorem dimensionPrimeField : DimensionPrimeField := by
  intro p _ k hk γ hγ M η n hn
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
  have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
    rw [show p + 3 + t - p - 1 = t + 2 by omega]
    nlinarith
  exact jointDimension_of_admissible (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
    (by norm_num) (by omega) (by omega) hba (PrimeField.polynomialAdmissible (p + 3 + t) hk)
    γ hγ M η n hn

theorem dimensionPrimeSquare : DimensionPrimeSquare := by
  intro p _ k hk γ hγ M η n hn
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
    rw [show t + 2 - 1 = t + 1 by omega]
    nlinarith
  obtain ⟨f, hf1, hP₀, hg, H, hH, hHp⟩ := jointDimension_of_admissible (q := p ^ 2) (e := 2)
    rfl (by norm_num) hk le_rfl (by omega) (by omega) hba
    (PrimeSquare.admissible (t + 2) hk) γ hγ M η n hn
  refine ⟨f, hf1, hP₀, hg, H, ?_, hHp⟩
  have e : ((p ^ 2 : ℕ) : ℝ) ^ (n * M) = (p : ℝ) ^ (2 * n * M) := by
    push_cast
    rw [← pow_mul, mul_assoc]
  rw [← e]
  exact hH

theorem exists_gamma (p k : ℕ) :
    ∃ γ : ℕ, (1 + 2 * cubeCorrelationConstant p k) ^ 2 ≤ 2 ^ γ := by
  obtain ⟨γ, hγ⟩ := pow_unbounded_of_one_lt ((1 + 2 * cubeCorrelationConstant p k) ^ 2)
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨γ, hγ.le⟩

theorem dimensionPrimeField_exists : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ, (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod p) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod p), (1 - η) * (p : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod p) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod p) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk
  obtain ⟨γ, hγ⟩ := exists_gamma p k
  exact ⟨failureConstant p k, failureConstant_pos p k,
    5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ,
    fun M η _ n hn => dimensionPrimeField p k hk γ hγ M η n hn⟩

theorem dimensionPrimeSquare_exists : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ,
    ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ, (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod (p ^ 2)) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          1 / (p : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        1 / (p : ℝ) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod (p ^ 2)), (1 - η) * (p : ℝ) ^ (2 * n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod (p ^ 2)) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod (p ^ 2)) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  intro p _ k hk
  obtain ⟨γ, hγ⟩ := exists_gamma p k
  exact ⟨failureConstant p k, failureConstant_pos p k,
    5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ,
    fun M η _ n hn => dimensionPrimeSquare p k hk γ hγ M η n hn⟩

theorem dimensionAdmissible_exists {p q e a b k : ℕ} [Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 2 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ (M : ℕ) (η : ℝ), 0 < η → ∀ n : ℕ,
      (p : ℝ) ^ (D * (M + 1) ^ (k - 1)) ≤ η * (p : ℝ) ^ n →
      ∃ f : (Fin n → ZMod q) → ℂ, (∀ x, ‖f x‖ = 1) ∧
        (∃ P₀ : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P₀ ∧
          (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P₀ x) : ℂ)‖) ∧
        (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ gowersNorm (k + 1) f ∧
        ∃ H : Finset (Fin M → Fin n → ZMod q), (1 - η) * (q : ℝ) ^ (n * M) ≤ H.card ∧
          ∀ h ∈ H, ∀ m : ℕ, 1 ≤ m → m ≤ M →
            ∀ P : (Fin n → ZMod q) → UnitAddCircle, IsNonclassicalPoly k P →
              1 / (m : ℝ) ≤ ‖𝔼 x, f x * conj (AddCircle.toCircle (P x) : ℂ)‖ →
              ∀ F : ((Fin M → ZMod q) → ℂ) → ℂ, c / m ≤
                𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  obtain ⟨γ, hγ⟩ := exists_gamma p k
  refine ⟨failureConstant p k, failureConstant_pos p k,
    5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ, fun M η _ n hn => ?_⟩
  obtain ⟨f, hf1, ⟨P₀, hP₀, hcorr⟩, hg, H, hH, hHp⟩ :=
    jointDimension_of_admissible hq he hk ha hb hab hba A γ hγ M η n hn
  exact ⟨f, hf1, ⟨P₀, hP₀, (rpow_neg_three_halves_le_inv p).trans hcorr⟩,
    (rpow_neg_three_halves_le_inv p).trans hg, H, hH, hHp⟩

theorem cubeParameterExponent_le_mul (k M : ℕ) :
    cubeParameterExponent k M ≤ (M + 1) ^ (k - 1) * cubeParameterExponent k 0 := by
  unfold cubeParameterExponent
  rw [mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd' : d ≤ k - 1 := by have := mem_range.1 hd; omega
  have h1 : M + 2 * k + 4 ≤ (M + 1) * (0 + 2 * k + 4) := by nlinarith
  have h2 : (M + 2 * k + 4) ^ d ≤ (M + 1) ^ (k - 1) * (0 + 2 * k + 4) ^ d :=
    calc (M + 2 * k + 4) ^ d ≤ ((M + 1) * (0 + 2 * k + 4)) ^ d := Nat.pow_le_pow_left h1 d
      _ = (M + 1) ^ d * (0 + 2 * k + 4) ^ d := mul_pow _ _ _
      _ ≤ (M + 1) ^ (k - 1) * (0 + 2 * k + 4) ^ d :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd')
  calc (d + 1) * (2 * k + 4) * (M + 2 * k + 4) ^ d
      ≤ (d + 1) * (2 * k + 4) * ((M + 1) ^ (k - 1) * (0 + 2 * k + 4) ^ d) :=
        Nat.mul_le_mul_left _ h2
    _ = (M + 1) ^ (k - 1) * ((d + 1) * (2 * k + 4) * (0 + 2 * k + 4) ^ d) := by ring

theorem threshold_nat_le (p k M : ℕ) (hp : 2 ≤ p) (hk : 2 ≤ k) :
    (M + 1) ^ 2 * (M + 2 * k + 4) * p ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      ((0 + 1) ^ 2 * (0 + 2 * k + 4) *
        p ^ (0 + 2 * k + 4 + 5 * cubeParameterExponent k 0)) ^ ((M + 1) ^ (k - 1)) := by
  have hD := cubeParameterExponent_le_mul k M
  have hY : M + 1 ≤ (M + 1) ^ (k - 1) :=
    calc M + 1 = (M + 1) ^ 1 := (pow_one _).symm
      _ ≤ (M + 1) ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  set Y := (M + 1) ^ (k - 1) with hYdef
  set E := cubeParameterExponent k M with hEdef
  set E₀ := cubeParameterExponent k 0 with hE₀def
  have hM : M + 1 ≤ p ^ M := Nat.lt_pow_self (by omega)
  have h1 : M + 2 * k + 4 ≤ (M + 1) * (2 * k + 4) := by nlinarith
  have h2 : 2 * k + 4 ≤ (2 * k + 4) ^ Y :=
    calc 2 * k + 4 = (2 * k + 4) ^ 1 := (pow_one _).symm
      _ ≤ (2 * k + 4) ^ Y := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (M + 1) ^ 3 ≤ p ^ (3 * M) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left hM 3
  have hexp : 3 * M + (M + 2 * k + 4 + 5 * E) ≤ (0 + 2 * k + 4 + 5 * E₀) * Y := by
    have h4 : (2 * k + 4) * (M + 1) ≤ (2 * k + 4) * Y := Nat.mul_le_mul_left _ hY
    nlinarith
  calc (M + 1) ^ 2 * (M + 2 * k + 4) * p ^ (M + 2 * k + 4 + 5 * E)
      ≤ (M + 1) ^ 2 * ((M + 1) * (2 * k + 4)) * p ^ (M + 2 * k + 4 + 5 * E) := by gcongr
    _ = (M + 1) ^ 3 * (2 * k + 4) * p ^ (M + 2 * k + 4 + 5 * E) := by ring
    _ ≤ p ^ (3 * M) * (2 * k + 4) ^ Y * p ^ (M + 2 * k + 4 + 5 * E) := by gcongr
    _ = (2 * k + 4) ^ Y * p ^ (3 * M + (M + 2 * k + 4 + 5 * E)) := by ring
    _ ≤ (2 * k + 4) ^ Y * p ^ ((0 + 2 * k + 4 + 5 * E₀) * Y) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
    _ = ((0 + 1) ^ 2 * (0 + 2 * k + 4) * p ^ (0 + 2 * k + 4 + 5 * E₀)) ^ Y := by
        rw [show (0 + 1) ^ 2 * (0 + 2 * k + 4) * p ^ (0 + 2 * k + 4 + 5 * E₀) =
          (2 * k + 4) * p ^ (0 + 2 * k + 4 + 5 * E₀) by ring, mul_pow, ← pow_mul]

theorem thresholdValue_eq (p k M : ℕ) : thresholdValue p k M =
    8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 *
      (((M + 1) ^ 2 * (M + 2 * k + 4) *
        p ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) : ℕ) : ℝ) := by
  unfold thresholdValue
  push_cast
  ring

theorem thresholdValue_le_pow (p k M : ℕ) [hp : Fact p.Prime] (hk : 2 ≤ k) :
    thresholdValue p k M ≤ thresholdValue p k 0 ^ ((M + 1) ^ (k - 1)) := by
  rw [thresholdValue_eq, thresholdValue_eq, mul_pow]
  have hC := cubeCorrelationConstant_nonneg p k
  have hA : 1 ≤ 8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 := by nlinarith
  have hY : (M + 1) ^ (k - 1) ≠ 0 := by positivity
  have hN := threshold_nat_le p k M hp.out.two_le hk
  have hN' : (((M + 1) ^ 2 * (M + 2 * k + 4) *
      p ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) : ℕ) : ℝ) ≤
      (((0 + 1) ^ 2 * (0 + 2 * k + 4) *
        p ^ (0 + 2 * k + 4 + 5 * cubeParameterExponent k 0) : ℕ) : ℝ) ^ ((M + 1) ^ (k - 1)) := by
    exact_mod_cast hN
  exact mul_le_mul (le_self_pow₀ hA hY) hN' (Nat.cast_nonneg _) (by positivity)

theorem cor_dimension_least (p k : ℕ) [hp : Fact p.Prime] (hk : 2 ≤ k) :
    IsLeast {D : ℤ | ∀ M : ℕ,
        thresholdValue p k M ≤ (p : ℝ) ^ (D * (((M + 1) ^ (k - 1) : ℕ) : ℤ))}
      ⌈Real.logb p (thresholdValue p k 0)⌉ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hT0 := thresholdValue_pos p k 0
  refine ⟨fun M => ?_, fun D hD => ?_⟩
  · have h1 : thresholdValue p k 0 ≤ (p : ℝ) ^ ⌈Real.logb p (thresholdValue p k 0)⌉ := by
      rw [← Real.rpow_intCast]
      calc thresholdValue p k 0 = (p : ℝ) ^ Real.logb p (thresholdValue p k 0) :=
            (Real.rpow_logb hp0 hp1.ne' hT0).symm
        _ ≤ (p : ℝ) ^ ((⌈Real.logb p (thresholdValue p k 0)⌉ : ℤ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hp1.le (Int.le_ceil _)
    calc thresholdValue p k M ≤ thresholdValue p k 0 ^ ((M + 1) ^ (k - 1)) :=
          thresholdValue_le_pow p k M hk
      _ ≤ ((p : ℝ) ^ ⌈Real.logb p (thresholdValue p k 0)⌉) ^ ((M + 1) ^ (k - 1)) :=
          pow_le_pow_left₀ hT0.le h1 _
      _ = (p : ℝ) ^ (⌈Real.logb p (thresholdValue p k 0)⌉ * (((M + 1) ^ (k - 1) : ℕ) : ℤ)) := by
          rw [zpow_mul, zpow_natCast]
  · have h := hD 0
    simp only [zero_add, one_pow, Nat.cast_one, mul_one] at h
    refine Int.ceil_le.2 ?_
    rw [Real.logb_le_iff_le_rpow hp1 hT0, Real.rpow_intCast]
    exact h

end P0018Explicit
