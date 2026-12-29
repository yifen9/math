module

public import P0030.Selection

@[expose] public section

namespace P0030

open Finset B0033

noncomputable section

universe u v w w'

section

variable {G : Type u} [Group G] [Fintype G] {k : Type v} [Field k] {V : Type w}
  [AddCommGroup V] [Module k V] {W : Type w'} [AddCommGroup W] [Module k W]
  [FiniteDimensional k W]

theorem mean_rank_le_of_uniform (K : ℕ) (F : G → V →ₗ[k] W)
    (hK : ∀ (s : ℕ) (B : G → V →ₗ[k] W), B 1 = 0 →
      (∀ g h, Module.finrank k (LinearMap.range (B (g * h) - B g - B h)) ≤ s) →
        ∀ h, Module.finrank k (LinearMap.range (B h)) ≤ K * s) :
    Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
      (6 * K + 3) * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) := by
  obtain ⟨B, hB1, hBd, hBF⟩ := cor_selection F
  show Fintype.card G * ∑ x, rk (F x) ≤ (6 * K + 3) * ∑ x, ∑ y, rk (F (x * y) - F x - F y)
  set q := Fintype.card G
  set T := ∑ x, ∑ y, rk (F (x * y) - F x - F y)
  set s := 6 * T / (q * q)
  have hBr : ∀ h, rk (B h) ≤ K * s := hK s B hB1 hBd
  have hF : ∀ h, rk (F h) ≤ rk (B h) + rk (B h - F h) := by
    intro h
    have e : F h = B h - (B h - F h) := by abel
    calc rk (F h) = rk (B h - (B h - F h)) := by rw [← e]
      _ ≤ rk (B h) + rk (B h - F h) := rk_sub_le _ _
  have h6 : s * (q * q) ≤ 6 * T := Nat.div_mul_le_self _ _
  have hsumB : ∑ x, rk (B x) ≤ q * (K * s) := by
    calc ∑ x, rk (B x) ≤ ∑ _x : G, K * s := sum_le_sum fun x _ => hBr x
      _ = q * (K * s) := by rw [sum_const, card_univ, smul_eq_mul]
  have hBF' : q * ∑ h, rk (B h - F h) ≤ 3 * T := hBF
  calc q * ∑ x, rk (F x) ≤ q * ∑ x, (rk (B x) + rk (B x - F x)) :=
        Nat.mul_le_mul_left _ (sum_le_sum fun x _ => hF x)
    _ = q * ∑ x, rk (B x) + q * ∑ x, rk (B x - F x) := by rw [sum_add_distrib, mul_add]
    _ ≤ q * (q * (K * s)) + 3 * T := add_le_add (Nat.mul_le_mul_left _ hsumB) hBF'
    _ = K * (s * (q * q)) + 3 * T := by ring
    _ ≤ K * (6 * T) + 3 * T := add_le_add (Nat.mul_le_mul_left _ h6) le_rfl
    _ = (6 * K + 3) * T := by ring

theorem uniform_of_integer (hG : (Fintype.card G : k) ≠ 0) (K : ℕ)
    (hK : ∀ (r : ℕ) (f : ℤ → V →ₗ[k] W), (∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) →
      ∀ j : ℤ, (f j - j • f 1).rank ≤ ((K * r : ℕ) : Cardinal))
    (s : ℕ) (B : G → V →ₗ[k] W) (hB1 : B 1 = 0)
    (hBd : ∀ g h, Module.finrank k (LinearMap.range (B (g * h) - B g - B h)) ≤ s) (h : G) :
    Module.finrank k (LinearMap.range (B h)) ≤ K * s := by
  show rk (B h) ≤ K * s
  let φ : ℤ → V →ₗ[k] W := fun j => B (h ^ j)
  have hφ : ∀ a b : ℤ, (φ (a + b) - φ a - φ b).rank ≤ s := by
    intro a b
    simp only [φ, zpow_add]
    rw [rank_eq_rk]
    exact_mod_cast hBd _ _
  have h1 := hK s φ hφ (orderOf h)
  have hφm : φ ((orderOf h : ℕ) : ℤ) = 0 := by
    simp only [φ, zpow_natCast, pow_orderOf_eq_one, hB1]
  have hφ1 : φ 1 = B h := by
    simp only [φ, zpow_one]
  rw [hφm, hφ1, zero_sub, rank_eq_rk] at h1
  have h2 : rk (-(((orderOf h : ℕ) : ℤ) • B h)) ≤ K * s := by exact_mod_cast h1
  rw [rk_neg] at h2
  have hm : ((orderOf h : ℕ) : k) ≠ 0 := by
    obtain ⟨t, ht⟩ := orderOf_dvd_card (x := h)
    intro h0
    apply hG
    rw [ht, Nat.cast_mul, h0, zero_mul]
  have h3 : rk (((orderOf h : ℕ) : ℤ) • B h) = rk (B h) := by
    rw [← Int.cast_smul_eq_zsmul k]
    unfold rk
    rw [LinearMap.range_smul _ _ (by exact_mod_cast hm)]
  omega

theorem cor_mean_rank_of_integer (hG : (Fintype.card G : k) ≠ 0) (K : ℕ)
    (hK : ∀ (r : ℕ) (f : ℤ → V →ₗ[k] W), (∀ a b : ℤ, (f (a + b) - f a - f b).rank ≤ r) →
      ∀ j : ℤ, (f j - j • f 1).rank ≤ ((K * r : ℕ) : Cardinal))
    (F : G → V →ₗ[k] W) :
    Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
      (6 * K + 3) * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) :=
  mean_rank_le_of_uniform K F fun s B hB1 hBd => uniform_of_integer hG K hK s B hB1 hBd

theorem cor_uniform_char_zero [CharZero k] (s : ℕ) (B : G → V →ₗ[k] W) (hB1 : B 1 = 0)
    (hBd : ∀ g h, Module.finrank k (LinearMap.range (B (g * h) - B g - B h)) ≤ s) (h : G) :
    Module.finrank k (LinearMap.range (B h)) ≤ 20000 * s :=
  uniform_of_integer (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) 20000
    (thm_integers.{v, w, w'} k V W) s B hB1 hBd h

theorem cor_mean_rank_120003 [CharZero k] (F : G → V →ₗ[k] W) :
    Fintype.card G * ∑ x, Module.finrank k (LinearMap.range (F x)) ≤
      120003 * ∑ x, ∑ y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) :=
  cor_mean_rank_of_integer (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) 20000
    (thm_integers.{v, w, w'} k V W) F

theorem cor_hom_eq_zero [CharZero k] (F : G → V →ₗ[k] W) (hF : ∀ x y, F (x * y) = F x + F y)
    (x : G) : F x = 0 := by
  have h := cor_mean_rank_120003 F
  have h0 : ∀ x y, Module.finrank k (LinearMap.range (F (x * y) - F x - F y)) = 0 := by
    intro x y
    rw [hF, add_sub_cancel_left, sub_self, LinearMap.range_zero, finrank_bot]
  simp only [h0, sum_const_zero, mul_zero, nonpos_iff_eq_zero, mul_eq_zero,
    Fintype.card_ne_zero, false_or, sum_eq_zero_iff, mem_univ, true_implies] at h
  exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (h x))

end

end

end P0030
