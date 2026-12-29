module

public import P0060.Basic

@[expose] public section

namespace P0060

open B0174.Statements

universe u

section Degenerate

variable {F : Type*} [Field F]

theorem one_le_max_padDist {n n' : ℕ} (T X : Matrix (Fin n) (Fin n) F) (h : T * X ≠ X * T)
    (T' X' : Matrix (Fin n') (Fin n') F) (h' : T' * X' = X' * T') :
    1 ≤ max (padDist T T') (padDist X X') := by
  by_contra hlt
  have hm := max_lt_iff.mp (not_le.mp hlt)
  have h1 : padDist T T' = 0 := by omega
  have h2 : padDist X X' = 0 := by omega
  have hT : pad (max n n') T = pad (max n n') T' :=
    sub_eq_zero.mp (B0174.eq_zero_of_rank_eq_zero (pad (max n n') T - pad (max n n') T') h1)
  have hX : pad (max n n') X = pad (max n n') X' :=
    sub_eq_zero.mp (B0174.eq_zero_of_rank_eq_zero (pad (max n n') X - pad (max n n') X') h2)
  have hn : n ≤ max n n' := le_max_left _ _
  have hn' : n' ≤ max n n' := le_max_right _ _
  have hz : pad (max n n') (T * X - X * T) = 0 := by
    rw [B0174.pad_sub, B0174.pad_mul hn, B0174.pad_mul hn, hT, hX, ← B0174.pad_mul hn',
      ← B0174.pad_mul hn', h', sub_self]
  have hr : (T * X - X * T).rank = 0 := by
    rw [← B0174.rank_pad hn, hz, Matrix.rank_zero]
  exact h (sub_eq_zero.mp (B0174.eq_zero_of_rank_eq_zero _ hr))

theorem far_iff_ne {R : Type*} [CommRing R] (f : R →+* F) (hf : Function.Injective f) {N : ℕ}
    (c : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1) (T X Y : Matrix (Fin N) (Fin N) R)
    (hTY : T * Y = Y * T) :
    (∀ (N' : ℕ) (T' X' Y' : Matrix (Fin N') (Fin N') F), T' * X' = X' * T' →
        T' * Y' = Y' * T' →
          c ≤ max (padDist (T.map f) T') (max (padDist (X.map f) X') (padDist (Y.map f) Y'))) ↔
      T * X ≠ X * T := by
  constructor
  · intro hfar hc
    have e1 : T.map f * X.map f = X.map f * T.map f := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hc]
    have e2 : T.map f * Y.map f = Y.map f * T.map f := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, hTY]
    have h := hfar N (T.map f) (X.map f) (Y.map f) e1 e2
    rw [padDist_self, padDist_self, padDist_self] at h
    have h' : c ≤ 0 := by simpa using h
    linarith
  · intro hne N' T' X' Y' h1 _
    have hne' : T.map f * X.map f ≠ X.map f * T.map f := by
      rw [← Matrix.map_mul, ← Matrix.map_mul]
      intro e
      exact hne (Matrix.map_injective hf e)
    have h := one_le_max_padDist _ _ hne' T' X' h1
    have h3 : 1 ≤ max (padDist (T.map f) T') (max (padDist (X.map f) X') (padDist (Y.map f) Y')) :=
      h.trans (max_le_max le_rfl (le_max_left _ _))
    have h4 : (1 : ℝ) ≤ ((max (padDist (T.map f) T')
        (max (padDist (X.map f) X') (padDist (Y.map f) Y')) : ℕ) : ℝ) := by
      exact_mod_cast h3
    refine hc1.trans ?_
    exact_mod_cast h4

end Degenerate

theorem rational_size_le (p : ℕ) (hp : p ≤ 83656) :
    11 * (p - 1) * (p ^ 2 + p) ≤ 644 * 10 ^ 13 := by
  have h : 11 * (p - 1) * (p ^ 2 + p) ≤ 11 * (83656 - 1) * (83656 ^ 2 + 83656) :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.sub_le_sub_right hp 1))
      (Nat.add_le_add (Nat.pow_le_pow_left hp 2) hp)
  exact h.trans (by norm_num)

theorem cor_rationalDegenerate (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp' : p ≤ 83656) :
    ∃ T X Y : Matrix (Fin (11 * (p - 1) * (p ^ 2 + p))) (Fin (11 * (p - 1) * (p ^ 2 + p))) ℚ,
      IsUnit T ∧ IsUnit X ∧ IsUnit Y ∧ X * Y = Y * X ∧ T * Y = Y * T ∧
      (T * X - X * T).rank = 2 * (p ^ 2 + p) ∧ T * X ≠ X * T ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        (∀ (N' : ℕ) (T' X' Y' : Matrix (Fin N') (Fin N') F), T' * X' = X' * T' →
          T' * Y' = Y' * T' →
            (11 * (p - 1) * (p ^ 2 + p) : ℝ) / (644 * 10 ^ 13) ≤
              max (padDist (T.map (algebraMap ℚ F)) T')
                (max (padDist (X.map (algebraMap ℚ F)) X') (padDist (Y.map (algebraMap ℚ F)) Y'))) ↔
          T * X ≠ X * T := by
  obtain ⟨T, X, Y, -, -, -, hT, hX, hY, -, -, hXY, hTY, hr, -⟩ := B0174.R0439.{0} p hp hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hne : T * X ≠ X * T := by
    intro e
    rw [e, sub_self, Matrix.rank_zero] at hr
    have : 0 < 2 * (p ^ 2 + p) := by positivity
    omega
  refine ⟨T, X, Y, hT, hX, hY, hXY, hTY, hr, hne, fun F _ _ => ?_⟩
  have hp3' : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hc0 : (0 : ℝ) < (11 * (p - 1) * (p ^ 2 + p) : ℝ) / (644 * 10 ^ 13) := by
    have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    exact div_pos (mul_pos (mul_pos (by norm_num) h1) (by positivity)) (by norm_num)
  have hc1 : (11 * (p - 1) * (p ^ 2 + p) : ℝ) / (644 * 10 ^ 13) ≤ 1 := by
    rw [div_le_one (by norm_num)]
    have h := rational_size_le p hp'
    have h' : ((11 * (p - 1) * (p ^ 2 + p) : ℕ) : ℝ) ≤ ((644 * 10 ^ 13 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)] at h'
    linarith
  exact far_iff_ne (algebraMap ℚ F) (algebraMap ℚ F).injective _ hc0 hc1 T X Y hTY

theorem cor_integerDegenerate (δ : ℝ) (hδ : 0 < δ) (K : ℕ)
    (hK : 44 * (2 * (⌈1 / δ⌉₊ + 4)) * (129600 * (2 * (⌈1 / δ⌉₊ + 4))) ≤ K)
    (hKJ : K ≤ 31 * 10 ^ 16) :
    ∃ T X Y : Matrix (Fin K) (Fin K) ℤ, (∃ σ : Equiv.Perm (Fin K), T = σ.permMatrix ℤ) ∧
      (X - 1) ^ 5 = 0 ∧ (Y - 1) ^ 5 = 0 ∧ X * Y = Y * X ∧ T * Y = Y * T ∧
      ((T * X - X * T).rank : ℝ) ≤ δ * K ∧ T * X ≠ X * T ∧
      ∀ (F : Type u) [Field F] [CharZero F],
        (∀ (N' : ℕ) (T' X' Y' : Matrix (Fin N') (Fin N') F), T' * X' = X' * T' →
          T' * Y' = Y' * T' →
            (K : ℝ) / (31 * 10 ^ 16) ≤ max (padDist (T.map (Int.castRingHom F)) T')
              (max (padDist (X.map (Int.castRingHom F)) X')
                (padDist (Y.map (Int.castRingHom F)) Y'))) ↔
          T * X ≠ X * T := by
  obtain ⟨T, X, Y, hT, -, -, hX5, hY5, -, hXY, hTY, hr, hfar⟩ := B0174.R0443.{0} δ hδ K hK
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hc0 : (0 : ℝ) < (K : ℝ) / (31 * 10 ^ 16) := by
    have : (0 : ℝ) < K := by exact_mod_cast hKpos
    positivity
  have hc1 : (K : ℝ) / (31 * 10 ^ 16) ≤ 1 := by
    rw [div_le_one (by norm_num)]
    exact_mod_cast hKJ
  have hinj : ∀ (E : Type) [Field E] [CharZero E], Function.Injective (Int.castRingHom E) :=
    fun E _ _ a b h => by simpa using h
  have hne : T * X ≠ X * T :=
    (far_iff_ne (Int.castRingHom ℚ) (hinj ℚ) _ hc0 hc1 T X Y hTY).mp (hfar ℚ)
  refine ⟨T, X, Y, hT, hX5, hY5, hXY, hTY, hr, hne, fun F _ _ => ?_⟩
  exact far_iff_ne (Int.castRingHom F) (fun a b h => by simpa using h) _ hc0 hc1 T X Y hTY

theorem cor_relatorTriple (F : Type u) [Field F] [CharZero F] (δ : ℝ) (hδ : 0 < δ) :
    ∃ (n : ℕ) (T X Y : Matrix (Fin n) (Fin n) F), 0 < n ∧ IsUnit T ∧ IsUnit X ∧ IsUnit Y ∧
      ((T * X * T⁻¹ * X⁻¹ - 1).rank : ℝ) < δ * n ∧ T * Y * T⁻¹ * Y⁻¹ = 1 ∧
      ∀ (n' : ℕ) (T' X' Y' : Matrix (Fin n') (Fin n') F), T' * X' = X' * T' →
        T' * Y' = Y' * T' →
          (n : ℝ) / (644 * 10 ^ 13) ≤ max (padDist T T') (max (padDist X X') (padDist Y Y')) := by
  obtain ⟨p, hp5, hp⟩ := Nat.exists_infinite_primes (⌈2 / (11 * δ)⌉₊ + 5)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨T, X, Y, -, -, -, hTu, hXu, hYu, -, -, -, hTY, hrank, hfar⟩ :=
    B0174.R0439.{u} p hp hp2
  have hNpos : 0 < 11 * (p - 1) * (p ^ 2 + p) :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (by omega)) (Nat.add_pos_right _ hp.pos)
  have hNR : ((11 * (p - 1) * (p ^ 2 + p) : ℕ) : ℝ) =
      11 * ((p : ℝ) - 1) * ((p : ℝ) ^ 2 + p) := by
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)]
    ring
  set T₁ := T.map (algebraMap ℚ F) with hT₁
  set X₁ := X.map (algebraMap ℚ F) with hX₁
  set Y₁ := Y.map (algebraMap ℚ F) with hY₁
  have hT₁u : IsUnit T₁ := hTu.map (algebraMap ℚ F).mapMatrix
  have hX₁u : IsUnit X₁ := hXu.map (algebraMap ℚ F).mapMatrix
  have hY₁u : IsUnit Y₁ := hYu.map (algebraMap ℚ F).mapMatrix
  have hT₁i : T₁ * T₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv T₁ ((Matrix.isUnit_iff_isUnit_det T₁).mp hT₁u)
  have hX₁i : X₁ * X₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv X₁ ((Matrix.isUnit_iff_isUnit_det X₁).mp hX₁u)
  have hY₁i : Y₁ * Y₁⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Y₁ ((Matrix.isUnit_iff_isUnit_det Y₁).mp hY₁u)
  have hTY₁ : T₁ * Y₁ = Y₁ * T₁ := by
    rw [hT₁, hY₁, ← Matrix.map_mul, ← Matrix.map_mul, hTY]
  have hTX₁ : (T₁ * X₁ - X₁ * T₁).rank ≤ 2 * (p ^ 2 + p) := by
    have e : T₁ * X₁ - X₁ * T₁ = (T * X - X * T).map (algebraMap ℚ F) := by
      change (algebraMap ℚ F).mapMatrix T * (algebraMap ℚ F).mapMatrix X -
        (algebraMap ℚ F).mapMatrix X * (algebraMap ℚ F).mapMatrix T =
        (algebraMap ℚ F).mapMatrix (T * X - X * T)
      rw [map_sub, map_mul, map_mul]
    rw [e, ← hrank]
    exact B0174.rank_map_le _ _
  have hrel : T₁ * X₁ * T₁⁻¹ * X₁⁻¹ - 1 = (T₁ * X₁ - X₁ * T₁) * T₁⁻¹ * X₁⁻¹ := by
    have h1 : X₁ * T₁ * T₁⁻¹ * X₁⁻¹ = 1 := by
      rw [Matrix.mul_assoc X₁ T₁, hT₁i, Matrix.mul_one, hX₁i]
    rw [Matrix.sub_mul, Matrix.sub_mul, h1]
  refine ⟨11 * (p - 1) * (p ^ 2 + p), T₁, X₁, Y₁, hNpos, hT₁u, hX₁u, hY₁u, ?_, ?_, ?_⟩
  · have hdiv : (2 / (11 * δ) : ℝ) < (p : ℝ) - 1 := by
      have h1 := Nat.le_ceil (2 / (11 * δ))
      have h2 : ((⌈2 / (11 * δ)⌉₊ + 5 : ℕ) : ℝ) ≤ p := by exact_mod_cast hp5
      push_cast at h2
      linarith
    have h11 : (2 : ℝ) < 11 * δ * ((p : ℝ) - 1) := by
      rw [div_lt_iff₀ (by positivity)] at hdiv
      linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hm : (0 : ℝ) < (p : ℝ) ^ 2 + p := by positivity
    have hb : ((T₁ * X₁ * T₁⁻¹ * X₁⁻¹ - 1).rank : ℝ) ≤ 2 * ((p : ℝ) ^ 2 + p) := by
      rw [hrel]
      have h1 := Matrix.rank_mul_le_left ((T₁ * X₁ - X₁ * T₁) * T₁⁻¹) X₁⁻¹
      have h2 := Matrix.rank_mul_le_left (T₁ * X₁ - X₁ * T₁) T₁⁻¹
      exact_mod_cast (h1.trans h2).trans hTX₁
    rw [hNR]
    nlinarith
  · rw [hTY₁, Matrix.mul_assoc Y₁ T₁, hT₁i, Matrix.mul_one, hY₁i]
  · intro n' T' X' Y' h1 h2
    have h := hfar F n' T' X' Y' h1 h2
    rw [← hNR] at h
    exact h

def AlgebraRankObstructionSameSize (F : Type u) [Field F] (R : Type u) [CommRing R]
    [Algebra F R] : Prop :=
  ∀ (g r : ℕ) (P : Fin r → FreeAlgebra F (Fin g)) (φ : FreeAlgebra F (Fin g) →ₐ[F] R),
    Function.Surjective φ → TwoSidedIdeal.ker φ = relIdeal P →
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) F),
        0 < n ∧ (∀ j, ((FreeAlgebra.lift F A (P j)).rank : ℝ) < δ * n) ∧
        ∀ B : Fin g → Matrix (Fin n) (Fin n) F, (∀ j, FreeAlgebra.lift F B (P j) = 0) →
          ∃ i, ε * n ≤ ((A i - B i).rank : ℝ)

theorem sameSize_of_algebraRankObstruction (F : Type u) [Field F] (R : Type u) [CommRing R]
    [Algebra F R] (h : AlgebraRankObstruction F R) : AlgebraRankObstructionSameSize F R := by
  intro g r P φ hφ hker
  obtain ⟨ε, hε, hδ⟩ := h g r P φ hφ hker
  refine ⟨ε, hε, fun δ hδ0 => ?_⟩
  obtain ⟨n, A, hn, hA, hfar⟩ := hδ δ hδ0
  refine ⟨n, A, hn, hA, fun B hB => ?_⟩
  obtain ⟨i, hi⟩ := hfar n B hB
  rw [padDist_same] at hi
  exact ⟨i, hi⟩

theorem cor_sameSizeAlgebra :
    (∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 3 ≤ k →
      AlgebraRankObstructionSameSize F (MvPolynomial (Fin k) F)) ∧
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R],
      3 ≤ ringKrullDim R → AlgebraRankObstructionSameSize ℂ R := by
  obtain ⟨h1, h2⟩ := B0174.R0442.{u}
  exact ⟨fun F _ _ k hk => sameSize_of_algebraRankObstruction F _ (h1 F k hk),
    fun R _ _ _ hR => sameSize_of_algebraRankObstruction ℂ R (h2 R hR)⟩

end P0060
