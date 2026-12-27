module

public import B0133.Main
public import P0018Explicit.Translate
public import P0018Explicit.LawInvariance
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace P0018Explicit

open Finset B0057 B0057.Statements B0133
open scoped BigOperators ComplexConjugate Classical

theorem jointFailure_of_admissible {p q e a b k : ℕ} [hp : Fact p.Prime] [NeZero q]
    (hq : q = p ^ e) (he : 1 ≤ e) (hk : 1 ≤ k) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : k + 1 ≤ p * a + b) (hba : k + 1 ≤ a + p * b) (A : AdmissibleFamily p q a b k)
    (M : ℕ) (η : ℝ) (n : ℕ)
    (hT : 8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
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
              𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) - F (fun a => f (x + ∑ i, a i • h i))‖ := by
  obtain ⟨C, hCdef⟩ : ∃ C, C = cubeCorrelationConstant p k := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact cubeCorrelationConstant_nonneg p k
  have hC : CubeCorrelationBound p k a b C := by
    rw [hCdef]
    exact cubeCorrelationBound_cubeCorrelationConstant p k a b hk ha hb hab hba
  rw [← hCdef] at hT
  have hden : 0 < 2 + C * 2 ^ (k + 2) := by positivity
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = 1 / (2 * (1 + 2 * C) * (M + 1)) := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτdef]; positivity
  obtain ⟨V, hV⟩ := exists_card_filter_ge A.family hq he M n (k + 1) hτ
  set W : (Fin n → ZMod q) → ResidueTriple p := (V : (Fin n → ZMod q) → ResidueTriple p)
    with hW
  obtain ⟨u, v, hcorr⟩ := exists_translate_correlation W
  have hmem : (fun x => W x + translate p u v) ∈ A.family.carrier n :=
    translate_mem_carrier A V.2 u v
  have hP₀ : IsNonclassicalPoly k (fun x => toCircle (p ^ 2) (W x).2.2) :=
    (A.isNonclassicalPoly n W V.2).2.2
  refine ⟨fun x => (AddCircle.toCircle (phase p (W x + translate p u v)) : ℂ),
    fun x => norm_toCircle _, ⟨_, hP₀, hcorr⟩,
    hcorr.trans (norm_expect_mul_conj_le_gowersNorm _ _ hP₀), ?_⟩
  refine ⟨univ.filter fun h : Fin M → Fin n → ZMod q =>
      ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
        |AffineInvariantFamily.patternLaw h W π -
          A.family.cubeLaw (AffineInvariantFamily.restriction h W 0) π| ≤ τ,
    ?_, fun h hh m hm1 hmM P hP hcm F => ?_⟩
  · refine le_trans ?_ hV
    have hcard : (Fintype.card (Fin M → Fin n → ZMod q) : ℝ) = (q : ℝ) ^ (n * M) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [pow_mul]
    rw [hcard]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
    have hLR : (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) ≤
        (p : ℝ) ^ (5 * cubeParameterExponent k M) := by
      exact_mod_cast card_cubeParameter_le_cubeParameterExponent A M
    have hτ2 : 1 / τ ^ 2 = 4 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 := by
      rw [hτdef]
      field_simp
      ring
    have hr : ((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) = ((M + 2 * k + 4 : ℕ) : ℝ) := by
      congr 1
      ring
    have hpow : (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) *
        (p : ℝ) ^ (5 * cubeParameterExponent k M) =
        (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) := by
      rw [← pow_add]
      congr 1
      ring
    have key : 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
        (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
          (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / p ^ n) / τ ^ 2 ≤ η := by
      calc 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
            (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
              (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1))) / p ^ n) / τ ^ 2
          = 2 * (Fintype.card (CubeParameter (A.family.filtration M) (k + 1)) : ℝ) *
            (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
              (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) / p ^ n * (1 / τ ^ 2) := by ring
        _ ≤ 2 * (p : ℝ) ^ (5 * cubeParameterExponent k M) *
            (((M + (k + 1 + 1 + (k + 1 + 1)) : ℕ) : ℝ) *
              (p : ℝ) ^ (M + (k + 1 + 1 + (k + 1 + 1)))) / p ^ n * (1 / τ ^ 2) := by
          gcongr
        _ = 8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
            (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) / p ^ n := by
          rw [hτ2, ← hpow, hr]
          ring
        _ ≤ η := by
          rw [div_le_iff₀ hpn]
          exact hT
    linarith
  · have hD : ∑ π : Finset (Fin (k + 1)) → (Fin M → ZMod q) → ResidueTriple p,
        |AffineInvariantFamily.patternLaw h (fun x => W x + translate p u v) π -
          A.family.cubeLaw (AffineInvariantFamily.restriction h
            (fun x => W x + translate p u v) 0) π| ≤ τ :=
      (sum_abs_patternLaw_sub_add_const A.family h W (translate p u v)).trans_le
        (mem_filter.1 hh).2
    have hkey := A.norm_expect_sub_le_mul_expect_norm hk ha hb hC0 hC ⟨_, hmem⟩ h hD P hP F
    dsimp only at hkey
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hMR : (m : ℝ) ≤ M := by exact_mod_cast hmM
    have hτC : τ * (1 + 2 * C) ≤ 1 / (2 * m) := by
      rw [hτdef]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hfin : 1 / (2 * m) ≤ (2 + C * 2 ^ (k + 2)) * 𝔼 x, ‖(AddCircle.toCircle (P x) : ℂ) -
        F (fun a => (AddCircle.toCircle (phase p
          (W (x + ∑ i, a i • h i) + translate p u v)) : ℂ))‖ := by
      have : 1 / (m : ℝ) - 1 / (2 * m) = 1 / (2 * m) := by field_simp; ring
      linarith
    have e : failureConstant p k / (m : ℝ) = (1 / (2 * m)) / (2 + C * 2 ^ (k + 2)) := by
      rw [failureConstant, ← hCdef, div_div, div_div]
      congr 1
      ring
    rw [e, div_le_iff₀ hden]
    linarith [hfin]

def JointFailurePrimeField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), p + 3 ≤ k →
    (1 / (2 : ℝ) ^ (p ^ 2 + 4 * p + 2 * k + 2) ≤ failureConstant p k ∧
      failureConstant p k ≤ 1 / (2 : ℝ) ^ (2 * k + 5)) ∧
    ∀ (M : ℕ) (η : ℝ) (n : ℕ),
      8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
          ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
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

def JointFailurePrimeSquare : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 2 ≤ k →
    (1 / (2 : ℝ) ^ (p ^ 2 + 4 * p + 2 * k + 2) ≤ failureConstant p k ∧
      failureConstant p k ≤ 1 / (2 : ℝ) ^ (2 * k + 5)) ∧
    ∀ (M : ℕ) (η : ℝ) (n : ℕ),
      8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
          ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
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

theorem jointFailurePrimeField : JointFailurePrimeField := by
  intro p _ k hk
  refine ⟨failureConstant_bounds p k, fun M η n hT => ?_⟩
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = p + 3 + t := ⟨k - (p + 3), by omega⟩
  have hba : p + 3 + t + 1 ≤ 2 + p * (p + 3 + t - p - 1) := by
    rw [show p + 3 + t - p - 1 = t + 2 by omega]
    nlinarith
  exact jointFailure_of_admissible (q := p) (e := 1) (pow_one p).symm le_rfl (by omega)
    (by norm_num) (by omega) (by omega) hba (PrimeField.admissible (p + 3 + t) hk) M η n hT

theorem jointFailurePrimeSquare : JointFailurePrimeSquare := by
  intro p _ k hk
  refine ⟨failureConstant_bounds p k, fun M η n hT => ?_⟩
  have hp2 := (Fact.out : p.Prime).two_le
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  have hba : t + 2 + 1 ≤ 1 + p * (t + 2 - 1) := by
    rw [show t + 2 - 1 = t + 1 by omega]
    nlinarith
  obtain ⟨f, hf1, hP₀, hg, H, hH, hHp⟩ := jointFailure_of_admissible (q := p ^ 2) (e := 2)
    rfl (by norm_num) (by omega) le_rfl (by omega) (by omega) hba
    (PrimeSquare.admissible (t + 2) hk) M η n hT
  refine ⟨f, hf1, hP₀, hg, H, ?_, hHp⟩
  have e : ((p ^ 2 : ℕ) : ℝ) ^ (n * M) = (p : ℝ) ^ (2 * n * M) := by
    push_cast
    rw [← pow_mul, mul_assoc]
  rw [← e]
  exact hH

theorem threshold_pow (p k : ℕ) [Fact p.Prime] (hk : 2 ≤ k) (C : ℝ) (γ : ℕ)
    (hγ : (1 + 2 * C) ^ 2 ≤ 2 ^ γ) (M : ℕ) :
    8 * (1 + 2 * C) ^ 2 * ((M : ℝ) + 1) ^ 2 * ((M + 2 * k + 4 : ℕ) : ℝ) *
        (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      (p : ℝ) ^ ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1)) := by
  have h := threshold_condition p k hk C γ hγ M (η := 1) one_pos
    ((5 * k ^ 2 * (2 * k + 4) ^ k + 4 * k + 14 + γ) * (M + 1) ^ (k - 1)) (by simp)
  rw [one_mul] at h
  exact h

theorem mul_pow_le_iff_logb {p : ℕ} (hp : 1 < p) {A η : ℝ} (hA : 0 < A) (hη : 0 < η)
    (X n : ℕ) : A * (p : ℝ) ^ X ≤ η * (p : ℝ) ^ n ↔ (X : ℝ) + Real.logb p (A / η) ≤ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hpX : (0 : ℝ) < (p : ℝ) ^ X := pow_pos hp0 X
  have e : (p : ℝ) ^ ((n : ℝ) - X) = (p : ℝ) ^ n / (p : ℝ) ^ X := by
    rw [Real.rpow_sub hp0, Real.rpow_natCast, Real.rpow_natCast]
  calc A * (p : ℝ) ^ X ≤ η * (p : ℝ) ^ n ↔ A / η ≤ (p : ℝ) ^ n / (p : ℝ) ^ X := by
        rw [div_le_div_iff₀ hη hpX, mul_comm η]
    _ ↔ A / η ≤ (p : ℝ) ^ ((n : ℝ) - X) := by rw [e]
    _ ↔ Real.logb p (A / η) ≤ (n : ℝ) - X := (Real.logb_le_iff_le_rpow hp1 (div_pos hA hη)).symm
    _ ↔ (X : ℝ) + Real.logb p (A / η) ≤ n := by constructor <;> intro h <;> linarith

theorem pow_le_of_logb_le {p X n : ℕ} (hp : 1 < p) {η : ℝ} (hη : 0 < η)
    (hn : (X : ℝ) + Real.logb p (1 / η) ≤ n) : (p : ℝ) ^ X ≤ η * (p : ℝ) ^ n := by
  have h := (mul_pow_le_iff_logb hp one_pos hη X n).2 hn
  rw [one_mul] at h
  exact h

theorem threshold_iff_logb (p k : ℕ) [hp : Fact p.Prime] (M : ℕ) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
        ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) ≤
      η * (p : ℝ) ^ n ↔
    ((M + 2 * k + 4 + 5 * cubeParameterExponent k M : ℕ) : ℝ) +
        Real.logb p (8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
          ((M + 2 * k + 4 : ℕ) : ℝ) / η) ≤ n := by
  have hC := cubeCorrelationConstant_nonneg p k
  have h1 : 0 < 1 + 2 * cubeCorrelationConstant p k := by linarith
  have hA : 0 < 8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
      ((M + 2 * k + 4 : ℕ) : ℝ) := by
    have h2 : (0 : ℝ) < ((M + 2 * k + 4 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < M + 2 * k + 4)
    have h3 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    exact mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos h1 2)) (pow_pos h3 2)) h2
  exact mul_pow_le_iff_logb hp.out.one_lt hA hη _ n

theorem rpow_neg_three_halves_le_inv (p : ℕ) [Fact p.Prime] :
    (p : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / (p : ℝ) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num)

noncomputable def thresholdValue (p k M : ℕ) : ℝ :=
  8 * (1 + 2 * cubeCorrelationConstant p k) ^ 2 * ((M : ℝ) + 1) ^ 2 *
    ((M + 2 * k + 4 : ℕ) : ℝ) * (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M)

theorem thresholdValue_pos (p k M : ℕ) [hp : Fact p.Prime] : 0 < thresholdValue p k M := by
  have hC := cubeCorrelationConstant_nonneg p k
  have h1 : 0 < 1 + 2 * cubeCorrelationConstant p k := by linarith
  have h2 : (0 : ℝ) < ((M + 2 * k + 4 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < M + 2 * k + 4)
  have h3 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  have h4 : (0 : ℝ) < (p : ℝ) ^ (M + 2 * k + 4 + 5 * cubeParameterExponent k M) :=
    pow_pos (by exact_mod_cast hp.out.pos) _
  unfold thresholdValue
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos h1 2)) (pow_pos h3 2)) h2) h4

theorem le_mul_pow_iff_ceil_logb_le {p : ℕ} (hp : 1 < p) {A η : ℝ} (hA : 0 < A) (hη : 0 < η)
    (n : ℕ) : A ≤ η * (p : ℝ) ^ n ↔ ⌈Real.logb p (A / η)⌉₊ ≤ n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  rw [mul_comm η, Nat.ceil_le, Real.logb_le_iff_le_rpow hp1 (div_pos hA hη), Real.rpow_natCast,
    div_le_iff₀ hη]

theorem cor_threshold_least (p k M : ℕ) [hp : Fact p.Prime] {η : ℝ} (hη : 0 < η) (n : ℕ) :
    thresholdValue p k M ≤ η * (p : ℝ) ^ n ↔
      ⌈Real.logb p (thresholdValue p k M / η)⌉₊ ≤ n :=
  le_mul_pow_iff_ceil_logb_le hp.out.one_lt (thresholdValue_pos p k M) hη n

end P0018Explicit
