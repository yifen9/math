module

public import P0031.Minors

@[expose] public section

namespace P0031

open Finset Matrix B0034 B0034.Statements NumberField IntermediateField Polynomial

theorem isIntegral_minor {K : Type*} [Field K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, IsIntegral ℤ (A i j)) (I J : Finset (Fin n)) : IsIntegral ℤ (minor A I J) := by
  unfold minor
  split_ifs
  · exact IsIntegral.det fun i j => hA _ _
  · exact isIntegral_zero

theorem re_det_one_add_single (B : Matrix (Fin 1) (Fin 1) ℂ) :
    (1 + Bᴴ * B).det.re = 1 + ‖B 0 0‖ ^ 2 := by
  rw [Matrix.det_unique, Complex.sq_norm, Complex.normSq_apply]
  simp only [Fin.default_eq_zero, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply,
    Fintype.sum_unique, Matrix.conjTranspose_apply, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem cor_root_two_example (δ : ℝ) (hδ : 0 < δ) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (A : Matrix (Fin 1) (Fin 1) K),
      ((1 : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤ δ ∧
      ∀ P : Matrix (Fin 1) (Fin 1) K, IsMonomial P →
        (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) →
          Real.log 2 / 2 ≤ graphHeight (A - P) := by
  have hT1 : 1 < 2 * Real.exp (2 * δ) - 1 := by
    have := Real.add_one_lt_exp (by positivity : 2 * δ ≠ 0)
    linarith
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (4 : ℝ) hT1
  have hl0 : 0 < l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h, pow_zero] at hl
      norm_num at hl
    · exact h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) hl0
  have hzi : IsIntegral ℚ z := ⟨X ^ l - C 2, monic_X_pow_sub_C 2 hl0.ne', by simp [hz]⟩
  let _ : NumberField ℚ⟮z⟯ :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ ℚ⟮z⟯).injective
      to_finiteDimensional := adjoin.finiteDimensional hzi }
  let y : ℚ⟮z⟯ := ⟨z, mem_adjoin_simple_self ℚ z⟩
  have hy : y ^ l = 2 := by
    apply (algebraMap ℚ⟮z⟯ ℂ).injective
    rw [map_pow, map_ofNat]
    exact hz
  have hz2 : ‖z‖ ^ l = 2 := by
    rw [← norm_pow, hz]
    simp
  have hσy : ∀ σ : ℚ⟮z⟯ →+* ℂ, ‖σ y‖ ^ l = 2 := fun σ => by
    rw [← norm_pow, ← map_pow, hy, map_ofNat]
    simp
  have hsq : ∀ σ : ℚ⟮z⟯ →+* ℂ, ‖σ y‖ ^ 2 ≤ 2 * Real.exp (2 * δ) - 1 := by
    intro σ
    by_contra hlt'
    have hlt := lt_of_not_ge hlt'
    have h1 := pow_lt_pow_left₀ hlt (by linarith) hl0.ne'
    rw [← pow_mul, mul_comm 2 l, pow_mul, hσy σ] at h1
    norm_num at h1
    linarith
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hl0.ne'] at hy
    exact two_ne_zero hy.symm
  have hyint : IsIntegral ℤ y := ⟨X ^ l - C 2, monic_X_pow_sub_C 2 hl0.ne', by simp [hy]⟩
  let A : Matrix (Fin 1) (Fin 1) ℚ⟮z⟯ := Matrix.of fun _ _ => y
  have hAdet : A.det ≠ 0 := by
    rw [Matrix.det_unique]
    exact hy0
  have hArank : A.rank = 1 := by
    rw [Matrix.rank_of_det_ne_zero hAdet, Fintype.card_fin]
  refine ⟨ℚ⟮z⟯, inferInstance, inferInstance, A, ?_, ?_⟩
  · have hfin : ∀ v : FinitePlace ℚ⟮z⟯, Real.log (univ.sup' univ_nonempty
        fun p : Finset (Fin 1) × Finset (Fin 1) => v (minor A p.1 p.2)) = 0 := by
      intro v
      have hle : univ.sup' univ_nonempty
          (fun p : Finset (Fin 1) × Finset (Fin 1) => v (minor A p.1 p.2)) ≤ 1 := by
        refine sup'_le _ _ fun p _ => ?_
        have h := FinitePlace.norm_le_one ℚ⟮z⟯ v.maximalIdeal
          (⟨minor A p.1 p.2, isIntegral_minor A (fun _ _ => hyint) p.1 p.2⟩ : 𝓞 ℚ⟮z⟯)
        rwa [FinitePlace.norm_embedding_eq] at h
      have hge : 1 ≤ univ.sup' univ_nonempty
          (fun p : Finset (Fin 1) × Finset (Fin 1) => v (minor A p.1 p.2)) := by
        have h := le_sup' (fun p : Finset (Fin 1) × Finset (Fin 1) => v (minor A p.1 p.2))
          (mem_univ (∅, ∅))
        rwa [minor_empty, map_one] at h
      rw [le_antisymm hle hge, Real.log_one]
    have harch : ∀ σ : ℚ⟮z⟯ →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re) ≤
        Real.log 2 + 2 * δ := by
      intro σ
      rw [re_det_one_add_single]
      show Real.log (1 + ‖σ y‖ ^ 2) ≤ _
      rw [← Real.log_exp (2 * δ), ← Real.log_mul two_ne_zero (Real.exp_pos _).ne']
      exact Real.log_le_log (by positivity) (by linarith [hsq σ])
    have hsum := sum_le_sum fun σ (_ : σ ∈ (univ : Finset (ℚ⟮z⟯ →+* ℂ))) => harch σ
    rw [sum_const, card_univ, NumberField.Embeddings.card, nsmul_eq_mul] at hsum
    have hd : (0 : ℝ) < Module.finrank ℚ ℚ⟮z⟯ := by exact_mod_cast Module.finrank_pos
    unfold graphHeight
    simp only [hfin, finsum_zero, add_zero]
    rw [hArank, Nat.cast_one]
    have hh : (∑ σ : ℚ⟮z⟯ →+* ℂ, Real.log ((1 + (A.map σ)ᴴ * A.map σ).det.re)) / 2 /
        Module.finrank ℚ ℚ⟮z⟯ ≤ Real.log 2 / 2 + δ := by
      rw [div_le_iff₀ hd]
      linarith
    linarith
  · intro P hP hζ
    obtain ⟨j, hj, -⟩ := hP.1 0
    have hj0 : j = 0 := Subsingleton.elim _ _
    subst hj0
    obtain ⟨k, hk, hk1⟩ := hζ 0 0 hj
    have hne' : y - P 0 0 ≠ 0 := by
      intro h0
      have hyP : y = P 0 0 := sub_eq_zero.1 h0
      have h1 : z ^ k = 1 := by
        have h2 : y ^ k = 1 := by rw [hyP, hk1]
        have h3 := congrArg (algebraMap ℚ⟮z⟯ ℂ) h2
        rwa [map_pow, map_one] at h3
      have h4 : ‖z‖ ^ k = 1 := by rw [← norm_pow, h1, norm_one]
      have h5 : ‖z‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hk.ne').1 h4
      rw [h5, one_pow] at hz2
      norm_num at hz2
    have hne : (A - P) 0 0 ≠ 0 := hne'
    have hrank : 1 ≤ (A - P).rank := by
      by_contra h0
      have := eq_zero_of_rank_eq_zero (A - P) (by omega)
      exact hne (congrFun (congrFun this 0) 0)
    have h := (thm_height ℚ⟮z⟯ 1 (A - P)).2.1.trans (thm_height ℚ⟮z⟯ 1 (A - P)).1
    have hr : (1 : ℝ) ≤ (A - P).rank := by exact_mod_cast hrank
    have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
    nlinarith

theorem cor_no_uniform_modulus (ε : ℝ) (hε : ε < Real.log 2 / 2) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ)
      (A : Matrix (Fin n) (Fin n) K),
        ((n : ℝ) - A.rank) + (graphHeight A - Real.log 2 / 2 * A.rank) ≤ δ * n →
          ∃ P : Matrix (Fin n) (Fin n) K, IsMonomial P ∧
            (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) ∧
              graphHeight (A - P) ≤ ε * n := by
  rintro ⟨δ, hδ, h⟩
  obtain ⟨K, _, _, A, hA, hP⟩ := cor_root_two_example δ hδ
  obtain ⟨P, hP1, hP2, hP3⟩ := h K 1 A (by rw [Nat.cast_one]; linarith)
  have := hP P hP1 hP2
  rw [Nat.cast_one] at hP3
  linarith

end P0031
