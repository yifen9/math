module

public import P0075.Theorems

public section

namespace P0075

open B0198 B0198.Arithmetic NumberField Module
open scoped ContDiff

theorem ray_sums_degree (d : ℕ) (W : ℝ → ℂ) (hw : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    (hs : tsupport W ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
    ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
      ‖∑ᶠ I : IntegralIdeal K, W (idealNorm I / Y) * χ.value I.val‖ ≤
        C * discriminantModulus χ.modulus ^ (2 * d + 3) * Y ^ (-1 - 2 / (d : ℝ)) := by
  obtain ⟨C, hC, h⟩ := smoothRaySum_degree (2 * d + 1) d W hw hc hs
  refine ⟨C, hC, fun K _ _ hd χ hχ Y hy => ?_⟩
  have hp : 0 < d := hd ▸ Module.finrank_pos (R := ℚ) (M := K)
  have hn : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have he : 1 - ((2 * d + 1 + 1 : ℕ) : ℝ) / d = -1 - 2 / (d : ℝ) := by
    push_cast
    field_simp
    ring
  have h' := h K hd χ hχ Y hy
  rw [he, show 2 * d + 1 + 2 = 2 * d + 3 by ring] at h'
  exact h'

theorem ray_sums_uniform (n : ℕ) (W : ℝ → ℂ) (hw : ContDiff ℝ ∞ W) (hc : HasCompactSupport W)
    (hs : tsupport W ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ n →
    ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
      ‖∑ᶠ I : IntegralIdeal K, W (idealNorm I / Y) * χ.value I.val‖ ≤
        C * discriminantModulus χ.modulus ^ ((n + 1) / 2 + 1) * Y ^ (1 / 2 : ℝ) := by
  have hex : ∀ d : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = d →
      ∀ χ : RayCharacter K, χ.Nonprincipal → ∀ Y : ℝ, 1 ≤ Y →
        ‖∑ᶠ I : IntegralIdeal K, W (idealNorm I / Y) * χ.value I.val‖ ≤
          C * discriminantModulus χ.modulus ^ ((d + 1) / 2 - 1 + 2) *
            Y ^ (1 - (((d + 1) / 2 - 1 + 1 : ℕ) : ℝ) / d) :=
    fun d => smoothRaySum_degree ((d + 1) / 2 - 1) d W hw hc hs
  choose C hC h using hex
  refine ⟨∑ d ∈ Finset.range (n + 1), C d,
    Finset.sum_pos (fun d _ => hC d) ⟨0, Finset.mem_range.2 (Nat.succ_pos n)⟩,
    fun K _ _ hK χ hχ Y hy => ?_⟩
  set d := finrank ℚ K
  have hp : 0 < d := Module.finrank_pos (R := ℚ) (M := K)
  have hD : 1 ≤ discriminantModulus χ.modulus := discriminantModulus_one χ.modulus
  have hCle : C d ≤ ∑ d ∈ Finset.range (n + 1), C d :=
    Finset.single_le_sum (f := C) (fun i _ => (hC i).le) (Finset.mem_range.2 (by omega))
  have hDle : discriminantModulus χ.modulus ^ ((d + 1) / 2 - 1 + 2) ≤
      discriminantModulus χ.modulus ^ ((n + 1) / 2 + 1) :=
    pow_le_pow_right₀ hD (by omega)
  have hm : (d : ℝ) ≤ 2 * (((d + 1) / 2 - 1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : d ≤ 2 * ((d + 1) / 2 - 1 + 1))
  have hdr : (0 : ℝ) < d := Nat.cast_pos.2 hp
  have hexp : 1 - (((d + 1) / 2 - 1 + 1 : ℕ) : ℝ) / d ≤ 1 / 2 := by
    have : (1 : ℝ) / 2 ≤ (((d + 1) / 2 - 1 + 1 : ℕ) : ℝ) / d := by
      rw [div_le_div_iff₀ two_pos hdr]
      linarith
    linarith
  have hYle : Y ^ (1 - (((d + 1) / 2 - 1 + 1 : ℕ) : ℝ) / d) ≤ Y ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy hexp
  have hD0 : 0 ≤ discriminantModulus χ.modulus := zero_le_one.trans hD
  refine (h d K rfl χ hχ Y hy).trans ?_
  exact mul_le_mul (mul_le_mul hCle hDle (pow_nonneg hD0 _)
    ((hC d).le.trans hCle)) hYle (Real.rpow_nonneg (zero_le_one.trans hy) _)
    (mul_nonneg ((hC d).le.trans hCle) (pow_nonneg hD0 _))

end P0075
