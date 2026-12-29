module

public import P0057.Theorems
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

namespace P0057

open B0156 Matrix Finset
open scoped MatrixOrder ComplexOrder

variable {n : ℕ}

lemma exchangeEnergy_mul (c : ℝ) (s : Fin n → ℝ) (ψ : Config n → ℂ) (i j : Fin n) :
    exchangeEnergy (fun k => c * s k) ψ i j = c ^ 2 * exchangeEnergy s ψ i j := by
  unfold exchangeEnergy
  rw [mul_sum]
  refine sum_congr rfl fun U _ => ?_
  by_cases h : i ∉ U ∧ j ∉ U
  · rw [ite_eq_left h, ite_eq_left h]
    have e : ((c * s i : ℝ) : ℂ) * ψ (insert i U) - ((c * s j : ℝ) : ℂ) * ψ (insert j U) =
        (c : ℂ) * ((s i : ℂ) * ψ (insert i U) - (s j : ℂ) * ψ (insert j U)) := by
      push_cast
      ring
    rw [e, Complex.normSq_mul, Complex.normSq_ofReal]
    ring
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

lemma expectation_exchangeOperator_mul (c : ℝ) (s : Fin n → ℝ) (u : Fin n → Fin n → ℝ)
    (hu : IsWeight u) (ψ : Config n → ℂ) :
    expectation (exchangeOperator (fun k => c * s k) u) ψ =
      c ^ 2 * expectation (exchangeOperator s u) ψ := by
  rw [expectation_exchangeOperator _ _ hu, expectation_exchangeOperator _ _ hu]
  simp only [exchangeEnergy_mul, Finset.mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma exchangeOperator_le_of_scaled {c C : ℝ} (s : Fin n → ℝ) {u w : Fin n → Fin n → ℝ}
    (hu : IsWeight u) (hw : IsWeight w)
    (h : exchangeOperator s u ≤ (C : ℂ) • exchangeOperator s w) :
    exchangeOperator (fun k => c * s k) u ≤ (C : ℂ) • exchangeOperator (fun k => c * s k) w := by
  refine le_of_expectation_le (isHermitian_exchangeOperator _ _)
    (isHermitian_ofReal_smul (isHermitian_exchangeOperator _ _) _) fun ψ => ?_
  rw [expectation_smul, expectation_exchangeOperator_mul c s u hu ψ,
    expectation_exchangeOperator_mul c s w hw ψ]
  have h1 := expectation_mono h ψ
  rw [expectation_smul] at h1
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg c)]

lemma le_sqrt_pow_ceil {K : ℝ} (hK : 1 ≤ K) :
    K ≤ Real.sqrt (8 / 7) ^ ⌈2 * Real.log K / Real.log (8 / 7)⌉₊ := by
  have h87 : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
  have hs : 0 < Real.sqrt (8 / 7) := Real.sqrt_pos.mpr (by norm_num)
  have hK0 : 0 < K := by linarith
  rw [← Real.log_le_log_iff hK0 (pow_pos hs _), Real.log_pow,
    Real.log_sqrt (by norm_num)]
  have hc := Nat.le_ceil (2 * Real.log K / Real.log (8 / 7))
  rw [div_le_iff₀ h87] at hc
  calc Real.log K = 2 * Real.log K / 2 := by ring
    _ ≤ (⌈2 * Real.log K / Real.log (8 / 7)⌉₊ * Real.log (8 / 7)) / 2 := by linarith
    _ = _ := by ring

lemma posSemidef_exchangeOperator (s : Fin n → ℝ) {w : Fin n → Fin n → ℝ} (hw : IsWeight w) :
    (exchangeOperator s w).PosSemidef := by
  refine posSemidef_of_expectation_nonneg (isHermitian_exchangeOperator s w) fun ψ => ?_
  rw [expectation_exchangeOperator s w hw]
  have : 0 ≤ ∑ i, ∑ j, w i j * exchangeEnergy s ψ i j :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hw.2.1 i j) (exchangeEnergy_nonneg s ψ i j)
  linarith

lemma real_smul_le_real_smul {C D : ℝ} (h : C ≤ D) {X : Operator n} (hX : X.PosSemidef) :
    (C : ℂ) • X ≤ (D : ℂ) • X := by
  refine le_of_expectation_le (isHermitian_ofReal_smul hX.isHermitian _)
    (isHermitian_ofReal_smul hX.isHermitian _) fun ψ => ?_
  rw [expectation_smul, expectation_smul]
  exact mul_le_mul_of_nonneg_right h (expectation_nonneg hX ψ)

theorem cor_bounded_field (K a : ℝ) (hK : 1 ≤ K) (ha : 0 < a) (s : Fin n → ℝ)
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (u w : Fin n → Fin n → ℝ) (hu : IsWeight u)
    (hw : IsWeight w) (hL : laplacian u ≤ laplacian w) :
    exchangeOperator s u ≤
      ((146 * (128 / 49) ^ ⌈2 * Real.log K / Real.log (8 / 7)⌉₊ : ℝ) : ℂ) •
        exchangeOperator s w := by
  have hs' : ∀ i, 1 ≤ s i / a ∧
      s i / a ≤ Real.sqrt (8 / 7) ^ ⌈2 * Real.log K / Real.log (8 / 7)⌉₊ := fun i =>
    ⟨by rw [le_div_iff₀ ha]; linarith [(hs i).1],
      le_trans (by rw [div_le_iff₀ ha, mul_comm]; exact (hs i).2) (le_sqrt_pow_ceil hK)⟩
  have h := thm_comparison _ n (fun i => s i / a) hs' u w hu hw hL
  have e : s = fun k => a * (s k / a) :=
    funext fun k => by rw [mul_comm a, div_mul_cancel₀ _ ha.ne']
  rw [e]
  exact exchangeOperator_le_of_scaled _ hu hw h

lemma comparison_factor_le {K : ℝ} (hK : 1 ≤ K) :
    146 * (128 / 49 : ℝ) ^ ⌈2 * Real.log K / Real.log (8 / 7)⌉₊ ≤ 146 * (128 / 49) * K ^ 15 := by
  have h87 : 0 < Real.log (8 / 7) := Real.log_pos (by norm_num)
  have h128 : 0 < Real.log (128 / 49) := Real.log_pos (by norm_num)
  have hlK : 0 ≤ Real.log K := Real.log_nonneg hK
  have hK0 : 0 < K := by linarith
  have hm : (⌈2 * Real.log K / Real.log (8 / 7)⌉₊ : ℝ) <
      2 * Real.log K / Real.log (8 / 7) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by linarith) h87.le)
  have hnum : 2 * Real.log (128 / 49) ≤ 15 * Real.log (8 / 7) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < (128 / 49) ^ 2)
      (by norm_num : ((128 : ℝ) / 49) ^ 2 ≤ (8 / 7) ^ 15)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  have h1 : (⌈2 * Real.log K / Real.log (8 / 7)⌉₊ : ℝ) * Real.log (128 / 49) ≤
      (2 * Real.log K / Real.log (8 / 7) + 1) * Real.log (128 / 49) :=
    mul_le_mul_of_nonneg_right hm.le h128.le
  have h2 : 2 * Real.log K / Real.log (8 / 7) * Real.log (128 / 49) ≤ 15 * Real.log K := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h87]
    nlinarith [mul_le_mul_of_nonneg_left hnum hlK]
  have h3 : (128 / 49 : ℝ) ^ ⌈2 * Real.log K / Real.log (8 / 7)⌉₊ ≤ 128 / 49 * K ^ 15 := by
    have hq : (0 : ℝ) < 128 / 49 := by norm_num
    rw [← Real.log_le_log_iff (pow_pos hq _) (mul_pos hq (pow_pos hK0 15)), Real.log_pow,
      Real.log_mul hq.ne' (pow_ne_zero 15 hK0.ne'), Real.log_pow]
    push_cast
    nlinarith [h1, h2]
  linarith

theorem cor_bounded_field_poly (K a : ℝ) (hK : 1 ≤ K) (ha : 0 < a) (s : Fin n → ℝ)
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (u w : Fin n → Fin n → ℝ) (hu : IsWeight u)
    (hw : IsWeight w) (hL : laplacian u ≤ laplacian w) :
    exchangeOperator s u ≤ ((146 * (128 / 49) * K ^ 15 : ℝ) : ℂ) • exchangeOperator s w :=
  le_trans (cor_bounded_field K a hK ha s hs u w hu hw hL)
    (real_smul_le_real_smul (comparison_factor_le hK) (posSemidef_exchangeOperator s hw))

lemma isWeight_mul {c : ℝ} (hc : 0 ≤ c) {w : Fin n → Fin n → ℝ} (hw : IsWeight w) :
    IsWeight fun i j => c * w i j :=
  ⟨fun i j => congrArg (c * ·) (hw.1 i j), fun i j => mul_nonneg hc (hw.2.1 i j),
    fun i => (congrArg (c * ·) (hw.2.2 i)).trans (mul_zero c)⟩

lemma laplacian_mul (c : ℝ) (w : Fin n → Fin n → ℝ) :
    laplacian (fun i j => c * w i j) = c • laplacian w := by
  ext i j
  simp only [laplacian, Matrix.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · rw [ite_eq_left h, ite_eq_left h, mul_sum]
  · rw [ite_eq_right h, ite_eq_right h]
    ring

lemma exchangeOperator_mul (c : ℝ) (s : Fin n → ℝ) (w : Fin n → Fin n → ℝ) :
    exchangeOperator s (fun i j => c * w i j) = (c : ℂ) • exchangeOperator s w := by
  unfold exchangeOperator
  rw [smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_smul, Complex.ofReal_mul]

theorem cor_two_sided (m : ℕ) (s : Fin n → ℝ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ Real.sqrt (8 / 7) ^ m)
    (u w : Fin n → Fin n → ℝ) (hu : IsWeight u) (hw : IsWeight w) (δ : ℝ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ < 1) (hlo : (1 - δ) • laplacian w ≤ laplacian u)
    (hup : laplacian u ≤ (1 + δ) • laplacian w) :
    ((1 - δ : ℝ) : ℂ) • exchangeOperator s w ≤
        ((146 * (128 / 49) ^ m : ℝ) : ℂ) • exchangeOperator s u ∧
      exchangeOperator s u ≤ ((146 * (128 / 49) ^ m * (1 + δ) : ℝ) : ℂ) • exchangeOperator s w := by
  constructor
  · have h := thm_comparison m n s hs (fun i j => (1 - δ) * w i j) u
      (isWeight_mul (by linarith) hw) hu (by rw [laplacian_mul (1 - δ) w]; exact hlo)
    rwa [exchangeOperator_mul (1 - δ) s w] at h
  · have h := thm_comparison m n s hs u (fun i j => (1 + δ) * w i j) hu
      (isWeight_mul (by linarith) hw) (by rw [laplacian_mul (1 + δ) w]; exact hup)
    rwa [exchangeOperator_mul (1 + δ) s w, real_smul_smul] at h

noncomputable def exclusionWeight (s : Fin n → ℝ) (U : Config n) : ℝ :=
  (∏ i ∈ U, (s i ^ 2)⁻¹) / ∏ i, (1 + (s i ^ 2)⁻¹)

noncomputable def exclusionEnergy (s : Fin n → ℝ) (F : Config n → ℂ) (i j : Fin n) : ℝ :=
  ∑ U : Config n, if i ∉ U ∧ j ∉ U then
    exclusionWeight s U * Complex.normSq (F (insert i U) - F (insert j U)) else 0

noncomputable def exclusionState (s : Fin n → ℝ) (F : Config n → ℂ) : Config n → ℂ :=
  fun U => (Real.sqrt (exclusionWeight s U) : ℂ) * F U

lemma exclusionWeight_pos {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) (U : Config n) :
    0 < exclusionWeight s U :=
  div_pos (prod_pos fun k _ => inv_pos.mpr (pow_pos (hs k) 2))
    (prod_pos fun k _ => by positivity)

theorem cor_exclusion_measure {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) :
    (∀ U, 0 < exclusionWeight s U) ∧ ∑ U : Config n, exclusionWeight s U = 1 := by
  refine ⟨exclusionWeight_pos hs, ?_⟩
  have hD : 0 < ∏ i, (1 + (s i ^ 2)⁻¹) := prod_pos fun i _ => by positivity
  unfold exclusionWeight
  rw [← Finset.sum_div, ← powerset_univ, ← prod_one_add]
  exact div_self hD.ne'

lemma exclusionWeight_insert {s : Fin n → ℝ} {U : Config n} {i : Fin n} (hi : i ∉ U) :
    exclusionWeight s (insert i U) = exclusionWeight s U * (s i ^ 2)⁻¹ := by
  unfold exclusionWeight
  rw [prod_insert hi]
  ring

lemma mul_sqrt_exclusionWeight_insert {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) {U : Config n}
    {i : Fin n} (hi : i ∉ U) :
    s i * Real.sqrt (exclusionWeight s (insert i U)) = Real.sqrt (exclusionWeight s U) := by
  rw [exclusionWeight_insert hi, Real.sqrt_mul (exclusionWeight_pos hs U).le, Real.sqrt_inv,
    Real.sqrt_sq (hs i).le, mul_comm (s i), mul_assoc, inv_mul_cancel₀ (hs i).ne', mul_one]

theorem cor_exclusion_energy {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) (F : Config n → ℂ)
    (i j : Fin n) : exchangeEnergy s (exclusionState s F) i j = exclusionEnergy s F i j := by
  unfold exchangeEnergy exclusionEnergy
  refine sum_congr rfl fun U _ => ?_
  by_cases h : i ∉ U ∧ j ∉ U
  · rw [ite_eq_left h, ite_eq_left h]
    have e : (s i : ℂ) * exclusionState s F (insert i U) -
        (s j : ℂ) * exclusionState s F (insert j U) =
        (Real.sqrt (exclusionWeight s U) : ℂ) * (F (insert i U) - F (insert j U)) := by
      simp only [exclusionState]
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        mul_sqrt_exclusionWeight_insert hs h.1, mul_sqrt_exclusionWeight_insert hs h.2, mul_sub]
    rw [e, Complex.normSq_mul, Complex.normSq_ofReal,
      Real.mul_self_sqrt (exclusionWeight_pos hs U).le]
  · rw [ite_eq_right h, ite_eq_right h]

lemma expectation_exchangeOperator_Ioi (s : Fin n → ℝ) {u : Fin n → Fin n → ℝ} (hu : IsWeight u)
    (ψ : Config n → ℂ) :
    expectation (exchangeOperator s u) ψ = ∑ i, ∑ j ∈ Ioi i, u i j * exchangeEnergy s ψ i j := by
  rw [expectation_exchangeOperator s u hu]
  exact (sum_Ioi_eq_half (f := fun i j => u i j * exchangeEnergy s ψ i j)
    (fun i j => by
      show u i j * exchangeEnergy s ψ i j = u j i * exchangeEnergy s ψ j i
      rw [hu.1 i j, exchangeEnergy_comm])
    (fun i => by
      show u i i * exchangeEnergy s ψ i i = 0
      rw [hu.2.2 i, zero_mul])).symm

lemma exclusion_le_of_le {s : Fin n → ℝ} (hs : ∀ k, 0 < s k) {u w : Fin n → Fin n → ℝ}
    (hu : IsWeight u) (hw : IsWeight w) {C : ℝ}
    (h : exchangeOperator s u ≤ (C : ℂ) • exchangeOperator s w) (F : Config n → ℂ) :
    ∑ i, ∑ j ∈ Ioi i, u i j * exclusionEnergy s F i j ≤
      C * ∑ i, ∑ j ∈ Ioi i, w i j * exclusionEnergy s F i j := by
  have h1 := expectation_mono h (exclusionState s F)
  rw [expectation_smul, expectation_exchangeOperator_Ioi s hu,
    expectation_exchangeOperator_Ioi s hw] at h1
  simpa only [cor_exclusion_energy hs] using h1

theorem cor_exclusion (m : ℕ) (s : Fin n → ℝ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ Real.sqrt (8 / 7) ^ m)
    (u w : Fin n → Fin n → ℝ) (hu : IsWeight u) (hw : IsWeight w)
    (hL : laplacian u ≤ laplacian w) (F : Config n → ℂ) :
    ∑ i, ∑ j ∈ Ioi i, u i j * exclusionEnergy s F i j ≤
      146 * (128 / 49) ^ m * ∑ i, ∑ j ∈ Ioi i, w i j * exclusionEnergy s F i j :=
  exclusion_le_of_le (fun k => lt_of_lt_of_le one_pos (hs k).1) hu hw
    (thm_comparison m n s hs u w hu hw hL) F

theorem cor_exclusion_bounded_field (K a : ℝ) (hK : 1 ≤ K) (ha : 0 < a) (s : Fin n → ℝ)
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (u w : Fin n → Fin n → ℝ) (hu : IsWeight u)
    (hw : IsWeight w) (hL : laplacian u ≤ laplacian w) (F : Config n → ℂ) :
    ∑ i, ∑ j ∈ Ioi i, u i j * exclusionEnergy s F i j ≤
      146 * (128 / 49) ^ ⌈2 * Real.log K / Real.log (8 / 7)⌉₊ *
        ∑ i, ∑ j ∈ Ioi i, w i j * exclusionEnergy s F i j :=
  exclusion_le_of_le (fun k => lt_of_lt_of_le ha (hs k).1) hu hw
    (cor_bounded_field K a hK ha s hs u w hu hw hL) F

theorem cor_biased_small (hn : n ≤ 1) (s : Fin n → ℝ) (u : Fin n → Fin n → ℝ) :
    exchangeOperator s u = 0 := by
  unfold exchangeOperator
  refine sum_eq_zero fun i _ => sum_eq_zero fun j hj => ?_
  have h1 : i < j := mem_Ioi.mp hj
  have h2 : (i : ℕ) < j := h1
  exact absurd j.isLt (by omega)

def pairWeight (a b x y : Fin n) : ℝ :=
  if x ≠ y ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) then 1 else 0

lemma isWeight_pairWeight (a b : Fin n) : IsWeight (pairWeight a b) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · unfold pairWeight
    by_cases h : x ≠ y ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
    · have h' : y ≠ x ∧ ((y = a ∧ x = b) ∨ (y = b ∧ x = a)) :=
        ⟨Ne.symm h.1, h.2.elim (fun h2 => Or.inr ⟨h2.2, h2.1⟩) fun h2 => Or.inl ⟨h2.2, h2.1⟩⟩
      rw [ite_eq_left h, ite_eq_left h']
    · have h' : ¬(y ≠ x ∧ ((y = a ∧ x = b) ∨ (y = b ∧ x = a))) := fun h2 =>
        h ⟨Ne.symm h2.1, h2.2.elim (fun h3 => Or.inr ⟨h3.2, h3.1⟩) fun h3 => Or.inl ⟨h3.2, h3.1⟩⟩
      rw [ite_eq_right h, ite_eq_right h']
  · unfold pairWeight
    split_ifs <;> norm_num
  · unfold pairWeight
    exact ite_eq_right fun h => h.1 rfl

lemma pairWeight_mul (a b : Fin n) (g : Fin n → Fin n → ℝ) (hg : ∀ x, g x x = 0) (x y : Fin n) :
    pairWeight a b x y * g x y =
      (if x = a ∧ y = b then g a b else 0) + (if x = b ∧ y = a then g b a else 0) := by
  unfold pairWeight
  by_cases hxy : x = y
  · rw [ite_eq_right fun h => h.1 hxy, zero_mul, hxy]
    by_cases h1 : y = a ∧ y = b
    · have h2 : y = b ∧ y = a := ⟨h1.2, h1.1⟩
      rw [ite_eq_left h1, ite_eq_left h2, ← h1.1, ← h1.2, hg, add_zero]
    · have h2 : ¬(y = b ∧ y = a) := fun h => h1 ⟨h.2, h.1⟩
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · by_cases h1 : x = a ∧ y = b
    · have h2 : ¬(x = b ∧ y = a) := fun h => hxy (h1.1.trans h.2.symm)
      rw [ite_eq_left ⟨hxy, Or.inl h1⟩, ite_eq_left h1, ite_eq_right h2, one_mul, add_zero, h1.1,
        h1.2]
    · by_cases h2 : x = b ∧ y = a
      · rw [ite_eq_left ⟨hxy, Or.inr h2⟩, ite_eq_right h1, ite_eq_left h2, one_mul, zero_add, h2.1,
          h2.2]
      · rw [ite_eq_right fun h => h.2.elim h1 h2, ite_eq_right h1, ite_eq_right h2, zero_mul,
          add_zero]

lemma sum_ite_and_eq (c : ℝ) (p q : Fin n) :
    ∑ x, ∑ y, (if x = p ∧ y = q then c else 0) = c := by
  have h1 : ∀ x, x ≠ p → ∑ y, (if x = p ∧ y = q then c else 0) = 0 := fun x hx =>
    sum_eq_zero fun y _ => ite_eq_right fun h => hx h.1
  have h2 : ∀ y, y ≠ q → (if p = p ∧ y = q then c else 0) = 0 := fun y hy =>
    ite_eq_right fun h => hy h.2
  rw [Fintype.sum_eq_single p h1, Fintype.sum_eq_single q h2]
  exact ite_eq_left ⟨rfl, rfl⟩

lemma sum_pairWeight_mul (a b : Fin n) (g : Fin n → Fin n → ℝ) (hg : ∀ x, g x x = 0) :
    ∑ x, ∑ y, pairWeight a b x y * g x y = g a b + g b a := by
  simp only [pairWeight_mul a b g hg, sum_add_distrib, sum_ite_and_eq]

def pathWeight {ι : Type*} (S : Finset ι) (c : ι → ℝ) (a b : ι → Fin n) (x y : Fin n) : ℝ :=
  ∑ k ∈ S, c k * pairWeight (a k) (b k) x y

lemma isWeight_pathWeight {ι : Type*} (S : Finset ι) {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k)
    (a b : ι → Fin n) : IsWeight (pathWeight S c a b) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x => ?_⟩
  · unfold pathWeight
    exact sum_congr rfl fun k _ => by rw [(isWeight_pairWeight (a k) (b k)).1 x y]
  · unfold pathWeight
    exact sum_nonneg fun k _ => mul_nonneg (hc k) ((isWeight_pairWeight (a k) (b k)).2.1 x y)
  · unfold pathWeight
    exact sum_eq_zero fun k _ => by rw [(isWeight_pairWeight (a k) (b k)).2.2 x, mul_zero]

lemma sum_pathWeight_mul {ι : Type*} (S : Finset ι) (c : ι → ℝ) (a b : ι → Fin n)
    (g : Fin n → Fin n → ℝ) (hg : ∀ x, g x x = 0) :
    ∑ x, ∑ y, pathWeight S c a b x y * g x y = ∑ k ∈ S, c k * (g (a k) (b k) + g (b k) (a k)) := by
  have e : ∀ x y, pathWeight S c a b x y * g x y =
      ∑ k ∈ S, c k * (pairWeight (a k) (b k) x y * g x y) := by
    intro x y
    unfold pathWeight
    rw [sum_mul]
    exact sum_congr rfl fun k _ => mul_assoc _ _ _
  calc ∑ x, ∑ y, pathWeight S c a b x y * g x y
      = ∑ x, ∑ y, ∑ k ∈ S, c k * (pairWeight (a k) (b k) x y * g x y) := by simp only [e]
    _ = ∑ x, ∑ k ∈ S, ∑ y, c k * (pairWeight (a k) (b k) x y * g x y) :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ k ∈ S, ∑ x, ∑ y, c k * (pairWeight (a k) (b k) x y * g x y) := sum_comm
    _ = ∑ k ∈ S, c k * (g (a k) (b k) + g (b k) (a k)) := sum_congr rfl fun k _ => by
        rw [← sum_pairWeight_mul (a k) (b k) g hg, mul_sum]
        exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm

lemma energy_pathWeight {ι : Type*} (S : Finset ι) (c : ι → ℝ) (a b : ι → Fin n)
    (f : Fin n → ℝ) :
    energy (pathWeight S c a b) f = ∑ k ∈ S, c k * (2 * (f (a k) - f (b k)) ^ 2) := by
  have h := sum_pathWeight_mul S c a b (fun x y => (f x - f y) ^ 2) fun x => by simp
  unfold energy
  refine h.trans (sum_congr rfl fun k _ => ?_)
  ring

lemma expectation_pathWeight {ι : Type*} (S : Finset ι) {c : ι → ℝ} (hc : ∀ k, 0 ≤ c k)
    (a b : ι → Fin n) (s : Fin n → ℝ) (ψ : Config n → ℂ) :
    expectation (exchangeOperator s (pathWeight S c a b)) ψ =
      ∑ k ∈ S, c k * exchangeEnergy s ψ (a k) (b k) := by
  rw [expectation_exchangeOperator s _ (isWeight_pathWeight S hc a b),
    sum_pathWeight_mul S c a b (exchangeEnergy s ψ) (exchangeEnergy_self s ψ), mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [exchangeEnergy_comm s ψ (b k) (a k)]
  ring

lemma isHermitian_laplacian {u : Fin n → Fin n → ℝ} (hu : IsWeight u) :
    (laplacian u).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp only [star_trivial, laplacian]
  by_cases h : i = j
  · rw [h]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hu.1 j i]

lemma laplacian_le_of_energy_le {u w : Fin n → Fin n → ℝ} (hu : IsWeight u) (hw : IsWeight w)
    (h : ∀ f, energy u f ≤ energy w f) : laplacian u ≤ laplacian w := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    ((isHermitian_laplacian hw).sub (isHermitian_laplacian hu)) fun f => ?_
  rw [star_trivial, sub_mulVec, dotProduct_sub, dotProduct_laplacian_mulVec hw,
    dotProduct_laplacian_mulVec hu]
  linarith [h f]

lemma walk_le_of_comparison {C : ℝ} (s : Fin n → ℝ)
    (h : ∀ u w : Fin n → Fin n → ℝ, IsWeight u → IsWeight w → laplacian u ≤ laplacian w →
      exchangeOperator s u ≤ (C : ℂ) • exchangeOperator s w)
    (ψ : Config n → ℂ) (v : ℕ → Fin n) (t : ℕ) :
    exchangeEnergy s ψ (v 0) (v t) ≤
      C * t * ∑ i ∈ range t, exchangeEnergy s ψ (v i) (v (i + 1)) := by
  have hc1 : ∀ _k : ℕ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hct : ∀ _k : ℕ, (0 : ℝ) ≤ t := fun _ => Nat.cast_nonneg t
  have hu := isWeight_pathWeight (range 1) hc1 (fun _ => v 0) (fun _ => v t)
  have hw := isWeight_pathWeight (range t) hct v (fun k => v (k + 1))
  have hL := laplacian_le_of_energy_le hu hw fun f => by
    rw [energy_pathWeight, energy_pathWeight, sum_range_one]
    have tel : f (v 0) - f (v t) = ∑ k ∈ range t, (f (v k) - f (v (k + 1))) :=
      (sum_range_sub' (fun k => f (v k)) t).symm
    have cs : (∑ k ∈ range t, (f (v k) - f (v (k + 1)))) ^ 2 ≤
        ((range t).card : ℝ) * ∑ k ∈ range t, (f (v k) - f (v (k + 1))) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    rw [card_range, ← tel] at cs
    have e : ∑ k ∈ range t, (t : ℝ) * (2 * (f (v k) - f (v (k + 1))) ^ 2) =
        2 * (t * ∑ k ∈ range t, (f (v k) - f (v (k + 1))) ^ 2) := by
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e]
    linarith
  have e := expectation_mono (h _ _ hu hw hL) ψ
  rw [expectation_smul, expectation_pathWeight _ hc1, expectation_pathWeight _ hct,
    sum_range_one, ← mul_sum] at e
  rw [mul_assoc]
  linarith

theorem cor_walk (m : ℕ) (s : Fin n → ℝ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ Real.sqrt (8 / 7) ^ m)
    (ψ : Config n → ℂ) (v : ℕ → Fin n) (t : ℕ) :
    exchangeEnergy s ψ (v 0) (v t) ≤
      146 * (128 / 49) ^ m * t * ∑ i ∈ range t, exchangeEnergy s ψ (v i) (v (i + 1)) :=
  walk_le_of_comparison s (fun u w hu hw hL => thm_comparison m n s hs u w hu hw hL) ψ v t

theorem cor_walk_bounded_field (K a : ℝ) (hK : 1 ≤ K) (ha : 0 < a) (s : Fin n → ℝ)
    (hs : ∀ i, a ≤ s i ∧ s i ≤ a * K) (ψ : Config n → ℂ) (v : ℕ → Fin n) (t : ℕ) :
    exchangeEnergy s ψ (v 0) (v t) ≤
      146 * (128 / 49) ^ ⌈2 * Real.log K / Real.log (8 / 7)⌉₊ * t *
        ∑ i ∈ range t, exchangeEnergy s ψ (v i) (v (i + 1)) :=
  walk_le_of_comparison s (fun u w hu hw hL => cor_bounded_field K a hK ha s hs u w hu hw hL) ψ v t

noncomputable def holeState (s : Fin n → ℝ) (z : Fin n → ℂ) (U : Config n) : ℂ :=
  ∑ k, if U = univ.erase k then (s k : ℂ) * z k else 0

lemma holeState_erase (s : Fin n → ℝ) (z : Fin n → ℂ) (k : Fin n) :
    holeState s z (univ.erase k) = (s k : ℂ) * z k := by
  have hne : ∀ k', k' ≠ k →
      (if univ.erase k = univ.erase k' then (s k' : ℂ) * z k' else 0) = 0 := by
    intro k' hk'
    refine ite_eq_right fun h => ?_
    have h1 : k' ∈ univ.erase k := mem_erase.mpr ⟨hk', mem_univ k'⟩
    rw [h] at h1
    simp at h1
  unfold holeState
  rw [Fintype.sum_eq_single k hne]
  exact ite_eq_left rfl

lemma holeState_eq_zero (s : Fin n → ℝ) (z : Fin n → ℂ) {U : Config n}
    (h : ∀ k, U ≠ univ.erase k) : holeState s z U = 0 :=
  sum_eq_zero fun k _ => ite_eq_right (h k)

lemma exchangeEnergy_holeState (s : Fin n → ℝ) (z : Fin n → ℂ) {i j : Fin n} (hij : i ≠ j) :
    exchangeEnergy s (holeState s z) i j = s i ^ 2 * s j ^ 2 * Complex.normSq (z i - z j) := by
  have hi : i ∉ (univ.erase j).erase i := by simp
  have hj : j ∉ (univ.erase j).erase i := by simp
  have e1 : insert i ((univ.erase j).erase i) = univ.erase j :=
    insert_erase (mem_erase.mpr ⟨hij, mem_univ i⟩)
  have e2 : insert j ((univ.erase j).erase i) = univ.erase i := by
    rw [erase_right_comm]
    exact insert_erase (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)
  unfold exchangeEnergy
  rw [sum_eq_single ((univ.erase j).erase i)]
  · rw [ite_eq_left ⟨hi, hj⟩, e1, e2, holeState_erase, holeState_erase]
    have e : (s i : ℂ) * ((s j : ℂ) * z j) - (s j : ℂ) * ((s i : ℂ) * z i) =
        ((s i * s j : ℝ) : ℂ) * -(z i - z j) := by
      push_cast
      ring
    rw [e, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_neg]
    ring
  · intro U _ hU
    by_cases h : i ∉ U ∧ j ∉ U
    · rw [ite_eq_left h]
      have h1 : holeState s z (insert i U) = 0 := holeState_eq_zero s z fun k hk => by
        have hjk : j = k := by
          by_contra hne
          have h2 : j ∈ univ.erase k := mem_erase.mpr ⟨hne, mem_univ j⟩
          rw [← hk] at h2
          rcases mem_insert.mp h2 with h3 | h3
          · exact hij h3.symm
          · exact h.2 h3
        rw [← hjk] at hk
        apply hU
        rw [← hk, erase_insert h.1]
      have h2 : holeState s z (insert j U) = 0 := holeState_eq_zero s z fun k hk => by
        have hik : i = k := by
          by_contra hne
          have h3 : i ∈ univ.erase k := mem_erase.mpr ⟨hne, mem_univ i⟩
          rw [← hk] at h3
          rcases mem_insert.mp h3 with h4 | h4
          · exact hij h4
          · exact h.1 h4
        rw [← hik] at hk
        apply hU
        rw [erase_right_comm, ← hk, erase_insert h.2]
      rw [h1, h2]
      simp
    · exact ite_eq_right h
  · intro h
    exact absurd (mem_univ _) h

lemma four_site_bound (K C W : ℝ) (hW : 0 < W) (s : Fin 4 → ℝ) (z : Fin 4 → ℂ)
    (hs0 : s 0 = K) (hs1 : s 1 = 1) (hs2 : s 2 = 1) (hs3 : s 3 = K)
    (hz0 : z 0 = 0) (hz1 : z 1 = 0) (hz2 : z 2 = 1) (hz3 : z 3 = 1)
    (h : ∀ u w : Fin 4 → Fin 4 → ℝ, IsWeight u → IsWeight w → laplacian u ≤ laplacian w →
      exchangeOperator s u ≤ (C : ℂ) • exchangeOperator s w) :
    W * K ^ 4 ≤ C * (W + 2) := by
  have hA : 0 ≤ W * (W + 2) := mul_nonneg hW.le (by linarith)
  have hB : 0 ≤ W + 2 := by linarith
  have hcu : ∀ k, 0 ≤ (![W] : Fin 1 → ℝ) k := by
    intro k
    fin_cases k
    exact hW.le
  have hcw : ∀ k, 0 ≤ (![W * (W + 2), W + 2, W * (W + 2)] : Fin 3 → ℝ) k := by
    intro k
    fin_cases k
    · exact hA
    · exact hB
    · exact hA
  have hu := isWeight_pathWeight univ hcu (![0] : Fin 1 → Fin 4) ![3]
  have hw := isWeight_pathWeight univ hcw (![0, 1, 2] : Fin 3 → Fin 4) ![1, 2, 3]
  have hL := laplacian_le_of_energy_le hu hw fun f => by
    rw [energy_pathWeight, energy_pathWeight, Fin.sum_univ_one, Fin.sum_univ_three]
    show W * (2 * (f 0 - f 3) ^ 2) ≤ W * (W + 2) * (2 * (f 0 - f 1) ^ 2) +
      (W + 2) * (2 * (f 1 - f 2) ^ 2) + W * (W + 2) * (2 * (f 2 - f 3) ^ 2)
    nlinarith [sq_nonneg (W * (f 0 - f 1) - (f 1 - f 2)),
      sq_nonneg (W * (f 2 - f 3) - (f 1 - f 2)),
      mul_nonneg hW.le (sq_nonneg (f 0 - f 1 - (f 2 - f 3)))]
  have e := expectation_mono (h _ _ hu hw hL) (holeState s z)
  rw [expectation_smul, expectation_pathWeight _ hcu, expectation_pathWeight _ hcw,
    Fin.sum_univ_one, Fin.sum_univ_three] at e
  replace e : W * exchangeEnergy s (holeState s z) 0 3 ≤
      C * (W * (W + 2) * exchangeEnergy s (holeState s z) 0 1 +
        (W + 2) * exchangeEnergy s (holeState s z) 1 2 +
        W * (W + 2) * exchangeEnergy s (holeState s z) 2 3) := e
  have E03 : exchangeEnergy s (holeState s z) 0 3 = K ^ 4 := by
    rw [exchangeEnergy_holeState s z (i := 0) (j := 3) (by decide)]
    rw [hs0, hs3, hz0, hz3, zero_sub, Complex.normSq_neg, Complex.normSq_one]
    ring
  have E01 : exchangeEnergy s (holeState s z) 0 1 = 0 := by
    rw [exchangeEnergy_holeState s z (i := 0) (j := 1) (by decide)]
    rw [hz0, hz1, sub_self, Complex.normSq_zero, mul_zero]
  have E12 : exchangeEnergy s (holeState s z) 1 2 = 1 := by
    rw [exchangeEnergy_holeState s z (i := 1) (j := 2) (by decide)]
    rw [hs1, hs2, hz1, hz2, zero_sub, Complex.normSq_neg, Complex.normSq_one]
    ring
  have E23 : exchangeEnergy s (holeState s z) 2 3 = 0 := by
    rw [exchangeEnergy_holeState s z (i := 2) (j := 3) (by decide)]
    rw [hz2, hz3, sub_self, Complex.normSq_zero, mul_zero]
  rw [E03, E01, E12, E23] at e
  linarith

theorem cor_comparison_lower (K C : ℝ) (hK : 1 ≤ K)
    (h : ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, 1 ≤ s i ∧ s i ≤ K) → ∀ u w : Fin n → Fin n → ℝ,
      IsWeight u → IsWeight w → laplacian u ≤ laplacian w →
      exchangeOperator s u ≤ (C : ℂ) • exchangeOperator s w) :
    K ^ 4 ≤ C := by
  have hs : ∀ i, 1 ≤ (![K, 1, 1, K] : Fin 4 → ℝ) i ∧ (![K, 1, 1, K] : Fin 4 → ℝ) i ≤ K := by
    intro i
    fin_cases i
    · exact ⟨hK, le_rfl⟩
    · exact ⟨le_rfl, hK⟩
    · exact ⟨le_rfl, hK⟩
    · exact ⟨hK, le_rfl⟩
  by_contra hlt
  have hlt' : C < K ^ 4 := not_le.mp hlt
  have hd : 0 < K ^ 4 - C := sub_pos.mpr hlt'
  have hW : 0 < 2 * (|C| + 1) / (K ^ 4 - C) := div_pos (by positivity) hd
  have h2 : 2 * (|C| + 1) / (K ^ 4 - C) * (K ^ 4 - C) = 2 * (|C| + 1) :=
    div_mul_cancel₀ _ hd.ne'
  have h1 := four_site_bound K C _ hW ![K, 1, 1, K] (![0, 0, 1, 1] : Fin 4 → ℂ) rfl rfl rfl rfl
    rfl rfl rfl rfl (h 4 _ hs)
  set W := 2 * (|C| + 1) / (K ^ 4 - C)
  nlinarith [le_abs_self C]

end P0057
