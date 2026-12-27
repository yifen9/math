module

public import P0039.Theorems
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

universe u

namespace P0039

open B0118 Finset

noncomputable section

theorem sum_mul_norm_sub_sq {X : Type} [Fintype X] {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : X → H) (c : X → ℝ) (hc : ∑ x, c x = 0) :
    ∑ x, ∑ y, c x * c y * ‖φ x - φ y‖ ^ 2 = -2 * ‖∑ x, c x • φ x‖ ^ 2 := by
  have h := inner_sum_smul_sum_smul_of_sum_eq_zero φ hc φ hc
  rw [real_inner_self_eq_norm_sq] at h
  simp only [← pow_two] at h
  linarith

theorem cor_not_embeddable (α : ℝ) (hα : 0 < α) :
    ∃ m : ℕ, 3 ≤ m ∧ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (φ : Fin 2 × Fin m → H), ¬ ∀ x y,
        ‖φ x - φ y‖ ^ 2 = swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y ^ α := by
  obtain ⟨m, hm, hlt⟩ := exists_large_index hα
  refine ⟨m, hm, fun H _ _ φ hφ => ?_⟩
  have hS := sum_rpow_swapEnergy hm hα
  have hB := min_le_mul_one_sub_rpow hm hα
  have hE := sum_mul_norm_sub_sq φ (halfSign m) (sum_halfSign m)
  simp only [hφ] at hE
  rw [hS] at hE
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have h2 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos α
  have hbr : 0 < ((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) - ((m : ℝ) - 1) ^ (-α) := by
    linarith
  have hpos := mul_pos (mul_pos (mul_pos two_pos hm0) h2) hbr
  nlinarith [sq_nonneg ‖∑ x, halfSign m x • φ x‖]

theorem cor_swapEnergy_not_cnd (m : ℕ) (hm : 3 ≤ m) :
    ∑ x, halfSign m x = 0 ∧
      ∑ x, ∑ y, halfSign m x * halfSign m y *
          swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y =
        4 * m * (1 - 1 / ((m : ℝ) - 1)) ∧
      0 < 4 * m * (1 - 1 / ((m : ℝ) - 1)) := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have hval : ∑ x, ∑ y, halfSign m x * halfSign m y *
      swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y =
      4 * m * (1 - 1 / ((m : ℝ) - 1)) := by
    have h := sum_rpow_swapEnergy hm one_pos
    simp only [Real.rpow_one, Real.rpow_neg_one] at h
    rw [h]
    field_simp
    ring
  refine ⟨sum_halfSign m, hval, ?_⟩
  have hle : 1 / ((m : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have h1 : 0 < 1 - 1 / ((m : ℝ) - 1) := by linarith
  exact mul_pos (mul_pos (by norm_num) hm0) h1

theorem swapEnergy_real_mul {V : Type} [Fintype V] [DecidableEq V] {p : ℕ} (t : ℝ)
    (ψ : (V → Fin p) → ℂ) (i j : V) :
    swapEnergy p (fun c => (t : ℂ) * ψ c) i j = t ^ 2 * swapEnergy p ψ i j := by
  unfold swapEnergy
  have h : ∀ c : V → Fin p,
      star ((t : ℂ) * ψ c) * ((t : ℂ) * ψ c - (t : ℂ) * ψ (c ∘ Equiv.swap i j)) =
      ((t ^ 2 : ℝ) : ℂ) * (star (ψ c) * (ψ c - ψ (c ∘ Equiv.swap i j))) := by
    intro c
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  simp only [h]
  rw [← Finset.mul_sum, Complex.re_ofReal_mul]

theorem re_star_real_mul_self (t : ℝ) (z : ℂ) :
    (star ((t : ℂ) * z) * ((t : ℂ) * z)).re = t ^ 2 * (star z * z).re := by
  have h : star ((t : ℂ) * z) * ((t : ℂ) * z) = ((t ^ 2 : ℝ) : ℂ) * (star z * z) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul]

theorem sum_sq_halfAmplitude {m : ℕ} (hm : 3 ≤ m) :
    ∑ x, ∑ y, halfAmplitude m x y ^ 2 / 2 = m + m / ((m : ℝ) - 1) := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have key : ∀ s t : Fin 2, ∑ b : Fin m, ∑ b' : Fin m, halfAmplitude m (s, b) (t, b') ^ 2 / 2 =
      if s = t then (m : ℝ) * ((m : ℝ) - 1) * ((1 / ((m : ℝ) - 1)) ^ 2 / 2)
      else (m : ℝ) * (1 / 2) := by
    intro s t
    by_cases hst : s = t
    · have e : ∀ b b' : Fin m, halfAmplitude m (s, b) (t, b') ^ 2 / 2 =
          if b = b' then 0 else (1 / ((m : ℝ) - 1)) ^ 2 / 2 := fun b b' => by
        rw [halfAmplitude_apply]
        split_ifs <;> simp_all
      rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => e b b',
        sum_sum_ite_eq, ite_eq_left hst]
      ring
    · have e : ∀ b b' : Fin m, halfAmplitude m (s, b) (t, b') ^ 2 / 2 =
          if b = b' then 1 / 2 else 0 := fun b b' => by
        rw [halfAmplitude_apply]
        split_ifs <;> simp_all
      rw [Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => e b b',
        sum_sum_ite_eq, ite_eq_right hst]
      ring
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  rw [key, key, key, key]
  simp only [show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, eq_self,
    ite_true, ite_false]
  field_simp
  ring

theorem cor_norm_sq {m : ℕ} (hm : 3 ≤ m) :
    (∑ c, star (twoParticleVector (halfAmplitude m) c) *
      twoParticleVector (halfAmplitude m) c).re = m + m / ((m : ℝ) - 1) := by
  rw [sum_star_twoParticleVector_mul, Complex.re_sum, ← sum_sq_halfAmplitude hm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    simp [halfAmplitude_self]
  · rw [ite_eq_left (show x ≠ y from hxy),
      twoParticleVector_pairIndicator _ (halfAmplitude_symm m) hxy,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring

def normalisedVector (m : ℕ) : (Fin 2 × Fin m → Fin 2) → ℂ := fun c =>
  (((Real.sqrt ((m : ℝ) + m / ((m : ℝ) - 1)))⁻¹ : ℝ) : ℂ) * twoParticleVector (halfAmplitude m) c

theorem cor_normalised (α : ℝ) (hα : 0 < α) (m : ℕ) (hm : 3 ≤ m) :
    (∑ c, star (normalisedVector m c) * normalisedVector m c).re = 1 ∧
      ∑ x, ∑ y, halfSign m x * halfSign m y * swapEnergy 2 (normalisedVector m) x y ^ α =
        2 * m * 2 ^ α *
          (((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) - ((m : ℝ) - 1) ^ (-α)) /
            ((m : ℝ) + m / ((m : ℝ) - 1)) ^ α ∧
      (((m : ℝ) - 1) ^ (-α) < min α 1 →
        0 < ∑ x, ∑ y, halfSign m x * halfSign m y * swapEnergy 2 (normalisedVector m) x y ^ α) := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set N : ℝ := (m : ℝ) + m / ((m : ℝ) - 1) with hN
  have hN0 : 0 < N := by
    have : 0 < (m : ℝ) / ((m : ℝ) - 1) := div_pos (by linarith) hm1
    rw [hN]
    linarith
  set s : ℝ := (Real.sqrt N)⁻¹ with hs
  have hs2 : s ^ 2 = N⁻¹ := by
    rw [hs, inv_pow, Real.sq_sqrt hN0.le]
  have hv : normalisedVector m = fun c => (s : ℂ) * twoParticleVector (halfAmplitude m) c := rfl
  have hE : ∀ x y, swapEnergy 2 (normalisedVector m) x y ^ α =
      swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y ^ α / N ^ α := by
    intro x y
    rw [hv, swapEnergy_real_mul, hs2, inv_mul_eq_div,
      Real.div_rpow (swapEnergy_nonneg _ x y) hN0.le]
  have hsum : ∑ x, ∑ y, halfSign m x * halfSign m y * swapEnergy 2 (normalisedVector m) x y ^ α =
      2 * m * 2 ^ α *
        (((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) - ((m : ℝ) - 1) ^ (-α)) / N ^ α := by
    have e : ∀ x y, halfSign m x * halfSign m y * swapEnergy 2 (normalisedVector m) x y ^ α =
        halfSign m x * halfSign m y *
          swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y ^ α / N ^ α := by
      intro x y
      rw [hE]
      ring
    simp only [e, ← Finset.sum_div]
    rw [sum_rpow_swapEnergy hm hα]
  refine ⟨?_, hsum, fun hlt => ?_⟩
  · rw [hv, Complex.re_sum]
    simp only [re_star_real_mul_self]
    rw [← Finset.mul_sum, ← Complex.re_sum, cor_norm_sq hm, hs2, ← hN]
    exact inv_mul_cancel₀ hN0.ne'
  · rw [hsum]
    have hB := min_le_mul_one_sub_rpow hm hα
    have hm0 : (0 : ℝ) < m := by linarith
    have h2 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos α
    have hbr : 0 < ((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) -
        ((m : ℝ) - 1) ^ (-α) := by
      linarith
    exact div_pos (mul_pos (mul_pos (mul_pos two_pos hm0) h2) hbr) (Real.rpow_pos_of_pos hN0 α)

theorem cor_reducedMatrix_frobenius {V : Type} [Fintype V] [DecidableEq V] {p : ℕ}
    (ψ : (V → Fin p) → ℂ) (S : Finset V) {x : V} (hx : x ∉ S) :
    ∑ e, ∑ c, ‖reducedMatrix ψ S x e c‖ ^ 2 = (mergeMultiplicity V p : ℝ) * ∑ d, ‖ψ d‖ ^ 2 := by
  rw [← nsmul_eq_mul]
  exact sum_merge S hx (fun d => ‖ψ d‖ ^ 2)

theorem inv_lt_two_mul_one_sub_inv_iff {t : ℝ} (ht : 0 < t) :
    t⁻¹ < 2 * (1 - t⁻¹) ↔ 3 / 2 < t := by
  have h1 : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.ne'
  have h2 : 0 < t⁻¹ := inv_pos.mpr ht
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

theorem cor_power_criterion (α : ℝ) (hα : 0 < α) (m : ℕ) (hm : 3 ≤ m) :
    (0 < ∑ x, ∑ y, halfSign m x * halfSign m y *
        swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y ^ α ↔
      ((m : ℝ) - 1) ^ (-α) < ((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α)) ∧
    (m = 3 → (0 < ∑ x, ∑ y, halfSign m x * halfSign m y *
        swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y ^ α ↔
      Real.logb 2 (3 / 2) < α)) := by
  have h3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h2 : (0 : ℝ) < 2 ^ α := Real.rpow_pos_of_pos two_pos α
  have hK : (0 : ℝ) < 2 * m * 2 ^ α := mul_pos (mul_pos two_pos hm0) h2
  have key : 0 < ∑ x, ∑ y, halfSign m x * halfSign m y *
        swapEnergy 2 (twoParticleVector (halfAmplitude m)) x y ^ α ↔
      ((m : ℝ) - 1) ^ (-α) < ((m : ℝ) - 1) * (1 - (1 - 1 / ((m : ℝ) - 1)) ^ α) := by
    rw [sum_rpow_swapEnergy hm hα, mul_pos_iff_of_pos_left hK, sub_pos]
  refine ⟨key, fun h => ?_⟩
  rw [key]
  subst h
  have e1 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have e2 : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
  rw [e1, e2, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two,
    inv_lt_two_mul_one_sub_inv_iff h2,
    Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3 / 2)]

end

end P0039
