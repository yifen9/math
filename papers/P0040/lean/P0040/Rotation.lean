module

public import P0040.Families

@[expose] public section

namespace P0040

open B0122 Matrix
open scoped Matrix.Norms.L2Operator

theorem sum_norm_sq_superposedVector_sub_eq {L N : ℕ} {κ : ℝ} {G : Finset (ℝ × ℝ)}
    {s : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Bool} (hN : 1 ≤ N) (hM : G.card ≤ L)
    (hQ : branchTotal κ L G ≤ 1) (hs : ∀ g ∈ G, s g ∈ Set.Icc (0 : ℝ) 1) :
    ∑ c, ‖superposedVector L N κ G s σ c - referenceVector L N c‖ ^ 2 =
      2 * (1 - Real.sqrt (1 - branchTotal κ L G)) := by
  set a : ℝ := Real.sqrt (1 - branchTotal κ L G) - 1 with ha
  have key := star_dotProduct_self_eq (superposedVector L N κ G s σ - referenceVector L N)
  have hTR : star (tailVector L N κ G s σ) ⬝ᵥ referenceVector L N = 0 := by
    have h := star_reference_dotProduct_tail (κ := κ) (s := s) (σ := σ) hN hM
    have h' := congrArg star h
    rwa [star_dotProduct, star_star, star_zero] at h'
  simp only [superposedVector_sub_referenceVector, star_add, add_dotProduct, dotProduct_add,
    star_smul, smul_dotProduct, dotProduct_smul, star_dotProduct_referenceVector,
    star_reference_dotProduct_tail hN hM, star_tail_dotProduct hN hM hs, hTR,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at key
  have key' : ((∑ c, ‖(superposedVector L N κ G s σ - referenceVector L N) c‖ ^ 2 : ℝ) : ℂ) =
      ((a * a + branchTotal κ L G : ℝ) : ℂ) := by
    rw [superposedVector_sub_referenceVector, ← key, ha]
    simp only [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  have hsum := Complex.ofReal_injective key'
  simp only [Pi.sub_apply] at hsum
  rw [hsum]
  have ht2 : Real.sqrt (1 - branchTotal κ L G) ^ 2 = 1 - branchTotal κ L G :=
    Real.sq_sqrt (by linarith)
  rw [ha]
  linear_combination ht2

theorem cor_distance_exact {η : ℝ} (hη : 0 < η) {N L₀ : ℕ} (hN : 1 ≤ N) {s : ℝ × ℝ → ℝ}
    {σ : ℝ × ℝ → Bool} (hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1)
    (hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(kappa η / 10))) ^ L ≤ 1 / 4096) {L : ℕ}
    (hL : L₀ ≤ L) :
    ∑ c, ‖phaseVector N L₀ (kappa η) η s σ L c - referenceVector L N c‖ ^ 2 =
      2 * (1 - Real.sqrt (1 - branchTotal (kappa η) L (gridFamily η L))) := by
  have hQ : branchTotal (kappa η) L (gridFamily η L) ≤ 1 :=
    ((branchTotal_le_pow (kappa_pos hη).le (card_gridFamily_le η L)).trans (hL₀ L hL)).trans
      (by norm_num)
  rw [phaseVector, ite_eq_left hL]
  exact sum_norm_sq_superposedVector_sub_eq hN (card_gridFamily_le η L) hQ (hs L)

theorem norm_phaseGenerator_le {N L₀ : ℕ} {κ η : ℝ} {s : ℝ × ℝ → ℝ} {σ : ℝ × ℝ → Bool}
    (hN : 1 ≤ N) (hs : ∀ L, ∀ g ∈ gridFamily η L, s g ∈ Set.Icc (0 : ℝ) 1) (hκ : 0 ≤ κ)
    (hL₀ : ∀ L, L₀ ≤ L → (L : ℝ) * ((2 : ℝ) ^ (-(κ / 10))) ^ L ≤ 1 / 4096) (L : ℕ) :
    ‖phaseGenerator N L₀ κ η s σ L‖ ≤ rotationAngle L₀ κ η L ∧
      ‖phaseGenerator N L₀ κ η s σ L‖ ^ 2 ≤ 4 * L * ((2 : ℝ) ^ (-(κ / 10))) ^ L := by
  obtain ⟨hθ0, hθ2, -⟩ := rotationAngle_bounds (η := η) hκ hL₀ L
  have h : ‖phaseGenerator N L₀ κ η s σ L‖ ≤ rotationAngle L₀ κ η L := by
    rcases isRotationFamily_phaseGenerator (N := N) (L₀ := L₀) (κ := κ) (σ := σ) hN hs L with
      h | ⟨u, v, hu, hv, huv, h⟩
    · rw [h, norm_zero]
      exact hθ0
    · rw [h, norm_smul, Complex.norm_real, Real.norm_of_nonneg hθ0]
      exact mul_le_of_le_one_right hθ0 (norm_rotationGenerator_le hu hv huv)
  exact ⟨h, (pow_le_pow_left₀ (norm_nonneg _) h 2).trans hθ2⟩

end P0040
