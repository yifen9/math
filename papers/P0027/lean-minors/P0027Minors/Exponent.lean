module

public import P0027Minors.Generators
public import P0027Minors.Criterion
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

namespace P0027Minors

open B0062 B0062.Statements Matrix

universe u v

noncomputable def padId {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A : Matrix (Fin p) (Fin p) k) :
    Matrix (Fin (p + N)) (Fin (p + N)) k :=
  B0139.matrixDirectSum A 1

theorem padId_eq {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A : Matrix (Fin p) (Fin p) k) :
    padId N A = (Matrix.fromBlocks A 0 0 1).submatrix finSumFinEquiv.symm finSumFinEquiv.symm :=
  rfl

theorem padId_mul {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A B : Matrix (Fin p) (Fin p) k) :
    padId N (A * B) = padId N A * padId N B := by
  rw [padId_eq, padId_eq, padId_eq, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

theorem padId_one {k : Type*} [Field k] {p : ℕ} (N : ℕ) :
    padId N (1 : Matrix (Fin p) (Fin p) k) = 1 := by
  rw [padId_eq, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

theorem padId_sub {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A B : Matrix (Fin p) (Fin p) k) :
    padId N A - padId N B = (Matrix.fromBlocks (A - B) (0 : Matrix (Fin p) (Fin N) k) 0
      (0 : Matrix (Fin N) (Fin N) k)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := by
  rw [padId_eq, padId_eq]
  show (Matrix.fromBlocks A 0 0 1 - Matrix.fromBlocks B 0 0 1).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm = _
  congr 1
  ext (i | i) (j | j) <;> simp

theorem rank_fromBlocks_zero {k : Type*} [Field k] {p N : ℕ} (D : Matrix (Fin p) (Fin p) k) :
    (Matrix.fromBlocks D (0 : Matrix (Fin p) (Fin N) k) 0
      (0 : Matrix (Fin N) (Fin N) k)).rank = D.rank := by
  apply le_antisymm
  · have h : Matrix.fromBlocks D (0 : Matrix (Fin p) (Fin N) k) 0
        (0 : Matrix (Fin N) (Fin N) k) =
        Matrix.fromRows (1 : Matrix (Fin p) (Fin p) k) (0 : Matrix (Fin N) (Fin p) k) * D *
          Matrix.fromCols (1 : Matrix (Fin p) (Fin p) k) (0 : Matrix (Fin p) (Fin N) k) := by
      rw [Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols]
      simp
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h : D = (Matrix.fromBlocks D (0 : Matrix (Fin p) (Fin N) k) 0
        (0 : Matrix (Fin N) (Fin N) k)).submatrix Sum.inl Sum.inl := by
      ext i j
      simp
    conv_lhs => rw [h]
    exact Matrix.rank_submatrix_le _ _ _

theorem rank_padId_sub {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A B : Matrix (Fin p) (Fin p) k) :
    (padId N A - padId N B).rank = (A - B).rank := by
  rw [padId_sub, Matrix.rank_submatrix, rank_fromBlocks_zero]

theorem rank_padId_sub_one {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A : Matrix (Fin p) (Fin p) k) :
    (padId N A - 1).rank = (A - 1).rank := by
  rw [← padId_one (k := k) (p := p) N, rank_padId_sub]

theorem minorCount_padId {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A : Matrix (Fin p) (Fin p) k) :
    B0034.Statements.minorCount (padId N A) = B0034.Statements.minorCount A * 2 ^ N := by
  have h1 : (1 : Matrix (Fin N) (Fin N) k) = pmat k (1 : Equiv.Perm (Fin N)) := pmat_one.symm
  unfold padId
  rw [B0139.minorCount_matrixDirectSum, h1, minorCount_pmat]

noncomputable def padGL {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A : GL (Fin p) k) :
    GL (Fin (p + N)) k :=
  ⟨padId N (A : Matrix (Fin p) (Fin p) k),
    padId N ((A⁻¹ : GL (Fin p) k) : Matrix (Fin p) (Fin p) k),
    by rw [← padId_mul, Units.mul_inv, padId_one],
    by rw [← padId_mul, Units.inv_mul, padId_one]⟩

theorem padGL_val {k : Type*} [Field k] {p : ℕ} (N : ℕ) (A : GL (Fin p) k) :
    ((padGL N A : GL (Fin (p + N)) k) : Matrix (Fin (p + N)) (Fin (p + N)) k) =
      padId N (A : Matrix (Fin p) (Fin p) k) := rfl

def HasExponentModels (R : Type*) [CommRing R] (k : Type v) [Field k] (α : ℝ) : Prop :=
  ∃ c : EL 4 (MonoidAlgebra R V) → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧
    ∀ (F : Finset (EL 4 (MonoidAlgebra R V))) (η : ℝ), 0 < η →
      ∃ (n : ℕ) (θ : EL 4 (MonoidAlgebra R V) → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
          (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤
            η * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) ∧
        ∀ s ∈ B0139.Statements.elementaryGenerators R,
          Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k)) ≤ α * n

theorem exponentModels {R : Type*} [CommRing R] [Nontrivial R] (k : Type v) [Field k]
    (f : R →+* k) (hf : Function.Injective f) (α : ℝ) (hα : 1 < α) :
    HasExponentModels R k α := by
  classical
  obtain ⟨q, hq'⟩ : ∃ q : ℕ, (Real.logb 2 20 / 4 - 1) / (α - 1) ≤ q := ⟨_, Nat.le_ceil _⟩
  have hα' : 0 < α - 1 := by linarith
  have hq'' : Real.logb 2 20 / 4 - 1 ≤ q * (α - 1) := (div_le_iff₀ hα').mp hq'
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  refine ⟨fun g => sepWeight g / ((q : ℝ) + 1),
    fun g hg => div_pos (sepWeight_pos hg) (by positivity), fun F η hη => ?_⟩
  obtain ⟨m, θ, hm, hθ1, hdef, hsep, hgen⟩ := rankModels_generatorMinors f hf F η hη
  have hn : 0 < 4 * m + 4 * m * q := lt_of_lt_of_le (by omega) (Nat.le_add_right _ _)
  have hle : ((4 * m : ℕ) : ℝ) ≤ ((4 * m + 4 * m * q : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right _ _
  refine ⟨4 * m + 4 * m * q, fun g => padGL (4 * m * q) (θ g), hn, ?_, ?_, ?_, ?_⟩
  · apply Units.ext
    simp only [padGL_val, hθ1, Units.val_one, padId_one]
  · intro g hg h hh
    simp only [padGL_val]
    rw [← padId_mul, rank_padId_sub]
    exact (hdef g hg h hh).trans (mul_le_mul_of_nonneg_left hle hη.le)
  · intro g hg hg1
    simp only [padGL_val]
    rw [rank_padId_sub_one]
    have e : sepWeight g / ((q : ℝ) + 1) * ((4 * m + 4 * m * q : ℕ) : ℝ) =
        sepWeight g * ((4 * m : ℕ) : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hq1]
      push_cast
      ring
    rw [e]
    exact hsep g hg hg1
  · intro s hs
    simp only [padGL_val]
    rw [minorCount_padId, (hgen s hs).1]
    push_cast
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    push_cast
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 := mul_le_mul_of_nonneg_left hq'' (by positivity : (0 : ℝ) ≤ 4 * m)
    have h2 := mul_le_mul_of_nonneg_left hα.le (by positivity : (0 : ℝ) ≤ 4 * m)
    nlinarith [h1, h2, hm0]

theorem not_exponentModels_one {G : Type u} [Group G] (S : Set G) (k : Type v) [Field k]
    (h : B0139.Statements.RankModelsNeedManyMinors.{u, v} G S) :
    ¬ ∃ c : G → ℝ, (∀ g, g ≠ 1 → 0 < c g) ∧ ∀ (F : Finset G) (η : ℝ), 0 < η →
      ∃ (n : ℕ) (θ : G → GL (Fin n) k), 0 < n ∧ θ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, (((θ (g * h) : Matrix (Fin n) (Fin n) k) -
          (θ g : Matrix (Fin n) (Fin n) k) * (θ h : Matrix (Fin n) (Fin n) k)).rank : ℝ) ≤
            η * n) ∧
        (∀ g ∈ F, g ≠ 1 → c g * n ≤ (((θ g : Matrix (Fin n) (Fin n) k) - 1).rank : ℝ)) ∧
        ∀ s ∈ S, Real.logb 2 (B0034.Statements.minorCount (θ s : Matrix (Fin n) (Fin n) k)) ≤
          1 * n := by
  rintro ⟨c, hc, hmod⟩
  obtain ⟨F, η, hη, hF⟩ := h c hc
  obtain ⟨n, θ, hn, h1, hd, hs, hl⟩ := hmod F η hη
  obtain ⟨s, hsS, hs'⟩ := hF k n θ hn h1 hd hs
  have h2 := hl s hsS
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith [mul_pos hη hn']

theorem cor_exponentModels_int (k : Type v) [Field k] [CharZero k] :
    (∀ α : ℝ, 1 < α → HasExponentModels ℤ k α) ∧ ¬ HasExponentModels ℤ k 1 :=
  ⟨fun α hα => exponentModels k (Int.castRingHom k) (Int.castRingHom k).injective_int α hα,
    not_exponentModels_one _ k (thm_generators.{v}).2.2.1⟩

theorem cor_exponentModels_zmod (ℓ : ℕ) (hℓ : ℓ.Prime) (k : Type v) [Field k] [CharP k ℓ] :
    (∀ α : ℝ, 1 < α → HasExponentModels (ZMod ℓ) k α) ∧ ¬ HasExponentModels (ZMod ℓ) k 1 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  exact ⟨fun α hα =>
    exponentModels k (ZMod.castHom (dvd_refl ℓ) k) (ZMod.castHom_injective k) α hα,
    not_exponentModels_one _ k ((thm_generators.{v}).2.2.2.1 ℓ hℓ).2.2⟩

end P0027Minors
