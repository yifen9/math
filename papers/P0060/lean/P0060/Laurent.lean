module

public import P0060.Basic

public section

namespace P0060

open B0174.Statements

universe u

section Units

variable {F : Type*} [Field F] {n : ℕ}

theorem rank_comm_inv_right (x y : (Matrix (Fin n) (Fin n) F)ˣ) :
    (Units.val x * Units.val y⁻¹ - Units.val y⁻¹ * Units.val x).rank ≤
      (Units.val x * Units.val y - Units.val y * Units.val x).rank := by
  have e : Units.val x * Units.val y⁻¹ - Units.val y⁻¹ * Units.val x =
      Units.val y⁻¹ * (Units.val y * Units.val x - Units.val x * Units.val y) *
        Units.val y⁻¹ := by
    simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one]
  rw [e]
  exact (rank_conj_le _ _ _).trans (B0174.rank_sub_comm _ _).le

theorem rank_comm_inv_left (x y : (Matrix (Fin n) (Fin n) F)ˣ) :
    (Units.val x⁻¹ * Units.val y - Units.val y * Units.val x⁻¹).rank ≤
      (Units.val x * Units.val y - Units.val y * Units.val x).rank := by
  have e : Units.val x⁻¹ * Units.val y - Units.val y * Units.val x⁻¹ =
      Units.val x⁻¹ * (Units.val y * Units.val x - Units.val x * Units.val y) *
        Units.val x⁻¹ := by
    simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one]
  rw [e]
  exact (rank_conj_le _ _ _).trans (B0174.rank_sub_comm _ _).le

theorem rank_comm_inv_inv (x y : (Matrix (Fin n) (Fin n) F)ˣ) :
    (Units.val x⁻¹ * Units.val y⁻¹ - Units.val y⁻¹ * Units.val x⁻¹).rank ≤
      (Units.val x * Units.val y - Units.val y * Units.val x).rank := by
  have e : Units.val x⁻¹ * Units.val y⁻¹ - Units.val y⁻¹ * Units.val x⁻¹ =
      Units.val x⁻¹ * Units.val y⁻¹ * (Units.val x * Units.val y - Units.val y * Units.val x) *
        (Units.val y⁻¹ * Units.val x⁻¹) := by
    simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left,
      Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  rw [e]
  exact rank_conj_le _ _ _

end Units

theorem cor_laurent (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k) (δ : ℝ)
    (hδ : 0 < δ) :
    ∃ (n : ℕ) (A : Fin k ⊕ Fin k → Matrix (Fin n) (Fin n) F), 0 < n ∧
      (∀ a b, ((A a * A b - A b * A a).rank : ℝ) < δ * n) ∧
      (∀ i, A (Sum.inl i) * A (Sum.inr i) = 1 ∧ A (Sum.inr i) * A (Sum.inl i) = 1) ∧
      ∀ (m : ℕ) (B : Fin k ⊕ Fin k → Matrix (Fin m) (Fin m) F),
        (∀ a b, B a * B b = B b * B a) →
        (∀ i, B (Sum.inl i) * B (Sum.inr i) = 1 ∧ B (Sum.inr i) * B (Sum.inl i) = 1) →
        ∃ i, (n : ℝ) / (644 * 10 ^ 13) ≤ padDist (A (Sum.inl i)) (B (Sum.inl i)) := by
  obtain ⟨n, A, hn, hu, hc, hfar⟩ := B0174.R0440.{u} F k hk δ hδ
  have hu' : ∀ i, ∃ v : (Matrix (Fin n) (Fin n) F)ˣ, (v : Matrix (Fin n) (Fin n) F) = A i := hu
  choose U hU using hu'
  have hA : A = fun i => (U i : Matrix (Fin n) (Fin n) F) := funext fun i => (hU i).symm
  subst hA
  refine ⟨n, Sum.elim (fun i => (U i : Matrix (Fin n) (Fin n) F))
    (fun i => ((U i)⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ)), hn, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j)
    · exact hc i j
    · exact lt_of_le_of_lt (by exact_mod_cast rank_comm_inv_right (U i) (U j)) (hc i j)
    · exact lt_of_le_of_lt (by exact_mod_cast rank_comm_inv_left (U i) (U j)) (hc i j)
    · exact lt_of_le_of_lt (by exact_mod_cast rank_comm_inv_inv (U i) (U j)) (hc i j)
  · intro i
    exact ⟨Units.mul_inv (U i), Units.inv_mul (U i)⟩
  · intro m B hB _
    obtain ⟨i, hi⟩ := hfar m (fun i => B (Sum.inl i)) fun i j => hB _ _
    exact ⟨i, hi⟩

end P0060
