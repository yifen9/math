module

public import P0030Images.Theorems

@[expose] public section

namespace P0030Images

open Finset B0160 B0160.Statements

universe u v w w'

section

variable {K : Type v} [Field K] [Finite K] {m : Type w} {n : Type w'} [Fintype n]

omit [Finite K] in
theorem logImage_eq_rank_mul (T : Matrix m n K) :
    logImage T = T.rank * Real.log (Nat.card K) := by
  rw [logImage, Matrix.rank, Module.natCard_eq_pow_finrank (K := K), Nat.cast_pow, Real.log_pow]

theorem log_card_pos : 0 < Real.log (Nat.card K) :=
  Real.log_pos (by exact_mod_cast Finite.one_lt_card)

omit [Finite K] in
theorem sum_logImage_eq {ι : Type*} [Fintype ι] (T : ι → Matrix m n K) :
    ∑ i, logImage (T i) = (∑ i, ((T i).rank : ℝ)) * Real.log (Nat.card K) := by
  rw [sum_mul]
  exact sum_congr rfl fun i _ => logImage_eq_rank_mul _

omit [Finite K] in
theorem sum_sum_logImage_eq {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → κ → Matrix m n K) :
    ∑ i, ∑ j, logImage (T i j) =
      (∑ i, ∑ j, ((T i j).rank : ℝ)) * Real.log (Nat.card K) := by
  rw [sum_mul]
  exact sum_congr rfl fun i _ => sum_logImage_eq _

end

theorem cor_finite_field_groups {G : Type u} [Group G] [Fintype G] {K : Type v} [Field K]
    [Finite K] (hG : (Fintype.card G : K) ≠ 0) {m : Type w} {n : Type w'} [Fintype m]
    [Fintype n] (F : G → Matrix m n K) :
    (Fintype.card G : ℝ) * ∑ x, ((F x).rank : ℝ) ≤
      153 * ∑ x, ∑ y, ((F (x * y) - F x - F y).rank : ℝ) := by
  have h := cor_group_mean (isUnit_iff_ne_zero.mpr hG) F
  rw [sum_logImage_eq, sum_sum_logImage_eq (fun x y => F (x * y) - F x - F y), ← mul_assoc,
    ← mul_assoc] at h
  exact le_of_mul_le_mul_right h log_card_pos

theorem cor_finite_field_abelian {A : Type u} [AddCommGroup A] [Fintype A] {K : Type v} [Field K]
    [Finite K] (hA : (Fintype.card A : K) ≠ 0) {m : Type w} {n : Type w'} [Fintype m]
    [Fintype n] (F : A → Matrix m n K) :
    (∀ a, (Fintype.card A : ℝ) ^ 2 * ((F a).rank : ℝ) ≤
      24 * ∑ x, ∑ y, ((F (x + y) - F x - F y).rank : ℝ) +
        Fintype.card A * ∑ x, ((F (x + a) - F x - F a).rank : ℝ)) ∧
    (Fintype.card A : ℝ) * ∑ x, ((F x).rank : ℝ) ≤
      25 * ∑ x, ∑ y, ((F (x + y) - F x - F y).rank : ℝ) := by
  have hu : IsUnit (Fintype.card A : K) := isUnit_iff_ne_zero.mpr hA
  refine ⟨fun a => ?_, ?_⟩
  · have h := cor_abelian_pointwise hu F a
    rw [logImage_eq_rank_mul (F a), sum_sum_logImage_eq (fun x y => F (x + y) - F x - F y),
      sum_logImage_eq (fun x => F (x + a) - F x - F a)] at h
    have h' : ((Fintype.card A : ℝ) ^ 2 * ((F a).rank : ℝ)) * Real.log (Nat.card K) ≤
        (24 * ∑ x, ∑ y, ((F (x + y) - F x - F y).rank : ℝ) +
          Fintype.card A * ∑ x, ((F (x + a) - F x - F a).rank : ℝ)) *
            Real.log (Nat.card K) := by
      calc _ = (Fintype.card A : ℝ) ^ 2 * (((F a).rank : ℝ) * Real.log (Nat.card K)) := by ring
        _ ≤ _ := h
        _ = _ := by ring
    exact le_of_mul_le_mul_right h' log_card_pos
  · have h := cor_abelian_mean hu F
    rw [sum_logImage_eq, sum_sum_logImage_eq (fun x y => F (x + y) - F x - F y), ← mul_assoc,
      ← mul_assoc] at h
    exact le_of_mul_le_mul_right h log_card_pos

theorem cor_finite_field_unit_exponent {G : Type u} [Group G] {K : Type v} [Field K] [Finite K]
    {m : Type w} {n : Type w'} [Fintype m] [Fintype n] (F : G → Matrix m n K) (r : ℝ)
    (hF : ∀ x y, ((F (x * y) - F x - F y).rank : ℝ) ≤ r) (x : G) (k : ℕ) (hk : 0 < k)
    (hxk : x ^ k = 1) (hkK : (k : K) ≠ 0) : ((F x).rank : ℝ) ≤ 25 * r := by
  have hL := log_card_pos (K := K)
  have h := prop_unit_exponent G K m n F (r * Real.log (Nat.card K)) (fun a b => by
    rw [logImage_eq_rank_mul]
    exact mul_le_mul_of_nonneg_right (hF a b) hL.le) x k hk hxk (isUnit_iff_ne_zero.mpr hkK)
  rw [logImage_eq_rank_mul (F x), ← mul_assoc] at h
  exact le_of_mul_le_mul_right h hL

theorem cor_finite_field_failure_groups {G : Type u} [Group G] [Fintype G] {K : Type v} [Field K]
    [Finite K] (hG : (Nat.card (Group.Abelianization G) : K) = 0) :
    ∃ F : G → Matrix (Fin 1) (Fin 1) K, ∀ C : ℝ,
      C * ∑ x, ∑ y, ((F (x * y) - F x - F y).rank : ℝ) <
        (Fintype.card G : ℝ) * ∑ x, ((F x).rank : ℝ) := by
  obtain ⟨F, hF⟩ := cor_group_failure (G := G) (S := K) (by rw [hG]; exact not_isUnit_zero)
  refine ⟨F, fun C => ?_⟩
  have h := hF C
  rw [sum_logImage_eq, sum_sum_logImage_eq (fun x y => F (x * y) - F x - F y), ← mul_assoc,
    ← mul_assoc] at h
  exact lt_of_mul_lt_mul_right h log_card_pos.le

theorem cor_finite_field_failure_abelian {A : Type u} [AddCommGroup A] [Fintype A] {K : Type v}
    [Field K] [Finite K] (hA : (Fintype.card A : K) = 0) :
    ∃ F : A → Matrix (Fin 1) (Fin 1) K, ∀ C : ℝ,
      C * ∑ x, ∑ y, ((F (x + y) - F x - F y).rank : ℝ) <
        (Fintype.card A : ℝ) * ∑ x, ((F x).rank : ℝ) := by
  obtain ⟨F, hF⟩ := cor_abelian_failure (A := A) (S := K) (by rw [hA]; exact not_isUnit_zero)
  refine ⟨F, fun C => ?_⟩
  have h := hF C
  rw [sum_logImage_eq, sum_sum_logImage_eq (fun x y => F (x + y) - F x - F y), ← mul_assoc,
    ← mul_assoc] at h
  exact lt_of_mul_lt_mul_right h log_card_pos.le

end P0030Images
