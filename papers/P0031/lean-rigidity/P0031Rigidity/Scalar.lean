module

public import P0031Rigidity.Height
public import P0031Rigidity.Monomial

public section

namespace P0031Rigidity

open Finset Matrix B0034.Statements B0092.Statements NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem graphHeight_smul_one_of_pow_eq_two {x : K} {l : ℕ} (hl : 0 < l) (hx : x ^ l = 2)
    (n : ℕ) : graphHeight (x • (1 : Matrix (Fin n) (Fin n) K)) =
      n / 2 * Real.log (1 + 2 ^ ((2 : ℝ) / l)) := by
  have hre : ∀ σ : K →+* ℂ, ((1 + ((x • (1 : Matrix (Fin n) (Fin n) K)).map σ)ᴴ *
      (x • (1 : Matrix (Fin n) (Fin n) K)).map σ).det).re =
        (1 + 2 ^ ((2 : ℝ) / l)) ^ n := by
    intro σ
    have hmap : (x • (1 : Matrix (Fin n) (Fin n) K)).map σ = Matrix.diagonal fun _ => σ x := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero σ)]
    have hc : (starRingEnd ℂ) (σ x) * σ x = ((2 ^ ((2 : ℝ) / l) : ℝ) : ℂ) := by
      rw [Complex.conj_mul', ← norm_sq_embedding_of_pow_eq_two σ hl hx, Complex.ofReal_pow]
    have e : 1 + ((x • (1 : Matrix (Fin n) (Fin n) K)).map σ)ᴴ *
        (x • (1 : Matrix (Fin n) (Fin n) K)).map σ =
          Matrix.diagonal fun _ => (((1 + 2 ^ ((2 : ℝ) / l) : ℝ)) : ℂ) := by
      rw [hmap, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
        ← Matrix.diagonal_one, Matrix.diagonal_add]
      congr 1
      funext i
      simp only [Pi.star_apply, Complex.star_def, hc, Complex.ofReal_add, Complex.ofReal_one]
    rw [e, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hint : ∀ i j, IsIntegral ℤ ((x • (1 : Matrix (Fin n) (Fin n) K)) i j) := by
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul]
    refine (isIntegral_of_pow_eq_two hl hx).mul ?_
    by_cases h : i = j
    · rw [h, Matrix.one_apply_eq]
      exact isIntegral_one
    · rw [Matrix.one_apply_ne h]
      exact isIntegral_zero
  have hsum : ∑ σ : K →+* ℂ, Real.log ((1 + ((x • (1 : Matrix (Fin n) (Fin n) K)).map σ)ᴴ *
      (x • (1 : Matrix (Fin n) (Fin n) K)).map σ).det.re) =
        Module.finrank ℚ K * (n * Real.log (1 + 2 ^ ((2 : ℝ) / l))) := by
    simp only [hre, Real.log_pow, sum_const, card_univ, nsmul_eq_mul]
    rw [NumberField.Embeddings.card K ℂ]
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [B0092.graphHeight_eq, hsum, finiteHeight_eq_zero_of_isIntegral _ hint, add_zero,
    div_eq_iff hd.ne']
  ring

theorem rank_smul_one_of_pow_eq_two {x : K} {l : ℕ} (hl : 0 < l) (hx : x ^ l = 2) (n : ℕ) :
    (x • (1 : Matrix (Fin n) (Fin n) K)).rank = n := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hl.ne'] at hx
    exact two_ne_zero hx.symm
  have hdet : (x • (1 : Matrix (Fin n) (Fin n) K)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hx0
  have h := (B0034.det_ne_zero_iff_rank_eq _).mp hdet
  rwa [Fintype.card_fin] at h

theorem rank_smul_one_sub_of_pow_eq_two {n : ℕ} {x : K} {l : ℕ} (hx : x ^ l = 2)
    (P : Matrix (Fin n) (Fin n) K) (hP : IsMonomial P)
    (hζ : ∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) :
    (x • (1 : Matrix (Fin n) (Fin n) K) - P).rank = n := by
  obtain ⟨τ, c, hc, rfl⟩ := B0092.exists_monomialMatrix hP
  have hk : ∀ j, ∃ k : ℕ, 0 < k ∧ c j ^ k = 1 := by
    intro j
    have e : B0092.monomialMatrix τ c (τ j) j = c j := by simp [B0092.monomialMatrix]
    obtain ⟨k, hk, hck⟩ := hζ (τ j) j (by rw [e]; exact hc j)
    exact ⟨k, hk, by rw [e] at hck; exact hck⟩
  choose kf hkf using hk
  have hdet : (x • (1 : Matrix (Fin n) (Fin n) K) - B0092.monomialMatrix τ c).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have hrel : ∀ j, x * v (τ j) = c j * v j := by
      intro j
      have h := congrFun hv (τ j)
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_monomialMatrix,
        Equiv.symm_apply_apply, Pi.zero_apply, sub_eq_zero] at h
      exact h
    have hiter : ∀ (j : Fin n) (k : ℕ),
        x ^ k * v ((τ ^ k) j) = (∏ t ∈ range k, c ((τ ^ t) j)) * v j := by
      intro j k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ' τ k, Equiv.Perm.mul_apply, prod_range_succ, pow_succ x k]
        calc x ^ k * x * v (τ ((τ ^ k) j)) = x ^ k * (x * v (τ ((τ ^ k) j))) := by ring
          _ = x ^ k * (c ((τ ^ k) j) * v ((τ ^ k) j)) := by rw [hrel]
          _ = c ((τ ^ k) j) * (x ^ k * v ((τ ^ k) j)) := by ring
          _ = (∏ t ∈ range k, c ((τ ^ t) j)) * c ((τ ^ k) j) * v j := by rw [ih]; ring
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv0
    have hcyc := hiter j (orderOf τ)
    rw [pow_orderOf_eq_one τ, Equiv.Perm.one_apply] at hcyc
    have hxo : x ^ orderOf τ = ∏ t ∈ range (orderOf τ), c ((τ ^ t) j) :=
      mul_right_cancel₀ hj hcyc
    have hN : ∀ i, c i ^ (∏ m, kf m) = 1 := by
      intro i
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem kf (mem_univ i)
      rw [hq, pow_mul, (hkf i).2, one_pow]
    have hxN : x ^ (orderOf τ * ∏ m, kf m) = 1 := by
      rw [pow_mul, hxo, ← Finset.prod_pow]
      exact Finset.prod_eq_one fun t _ => hN _
    have hpos : 0 < orderOf τ * ∏ m, kf m :=
      Nat.mul_pos (orderOf_pos τ) (Finset.prod_pos fun m _ => (hkf m).1)
    have h2 : (2 : K) ^ (orderOf τ * ∏ m, kf m) = 1 := by
      rw [← hx, ← pow_mul, mul_comm l, pow_mul, hxN, one_pow]
    have h3 : ((2 ^ (orderOf τ * ∏ m, kf m) : ℕ) : K) = ((1 : ℕ) : K) := by
      push_cast
      exact h2
    have h4 : 2 ^ (orderOf τ * ∏ m, kf m) = 1 := Nat.cast_injective h3
    have h5 := Nat.le_self_pow hpos.ne' 2
    rw [h4] at h5
    exact absurd h5 (by norm_num)
  have h := (B0034.det_ne_zero_iff_rank_eq _).mp hdet
  rwa [Fintype.card_fin] at h

theorem cor_theta_smul_one_of_pow_eq_two {x : K} {l : ℕ} (hl : 0 < l) (hx : x ^ l = 2) (n : ℕ) :
    ((n : ℝ) - (x • (1 : Matrix (Fin n) (Fin n) K)).rank) +
      (graphHeight (x • (1 : Matrix (Fin n) (Fin n) K)) -
        Real.log 2 / 2 * (x • (1 : Matrix (Fin n) (Fin n) K)).rank) =
      n / 2 * Real.log ((1 + 2 ^ ((2 : ℝ) / l)) / 2) := by
  rw [rank_smul_one_of_pow_eq_two hl hx, graphHeight_smul_one_of_pow_eq_two hl hx,
    Real.log_div (by positivity) (by norm_num)]
  ring

theorem log_two_div_two_mul_le_graphHeight_smul_one_sub {n : ℕ} {x : K} {l : ℕ}
    (hx : x ^ l = 2) (P : Matrix (Fin n) (Fin n) K) (hP : IsMonomial P)
    (hζ : ∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) :
    Real.log 2 / 2 * n ≤ graphHeight (x • (1 : Matrix (Fin n) (Fin n) K) - P) := by
  have h := B0092.log_two_div_two_mul_rank_le (x • (1 : Matrix (Fin n) (Fin n) K) - P)
  rwa [rank_smul_one_sub_of_pow_eq_two hx P hP hζ] at h

theorem cor_scalar_root_two_family {x : K} {l : ℕ} (hl : 0 < l) (hx : x ^ l = 2) (n : ℕ) :
    ((n : ℝ) - (x • (1 : Matrix (Fin n) (Fin n) K)).rank) +
        (graphHeight (x • (1 : Matrix (Fin n) (Fin n) K)) -
          Real.log 2 / 2 * (x • (1 : Matrix (Fin n) (Fin n) K)).rank) =
        n / 2 * Real.log ((1 + 2 ^ ((2 : ℝ) / l)) / 2) ∧
      ∀ P : Matrix (Fin n) (Fin n) K, IsMonomial P →
        (∀ i j, P i j ≠ 0 → ∃ k : ℕ, 0 < k ∧ P i j ^ k = 1) →
        (x • (1 : Matrix (Fin n) (Fin n) K) - P).rank = n ∧
          Real.log 2 / 2 * n ≤ graphHeight (x • (1 : Matrix (Fin n) (Fin n) K) - P) :=
  ⟨cor_theta_smul_one_of_pow_eq_two hl hx n, fun P hP hζ =>
    ⟨rank_smul_one_sub_of_pow_eq_two hx P hP hζ,
      log_two_div_two_mul_le_graphHeight_smul_one_sub hx P hP hζ⟩⟩

end P0031Rigidity
