module

public import P0060.Basic

@[expose] public section

namespace P0060

open B0174.Statements

universe u

theorem min_pos_of_pos {δ : ℝ} (hδ : 0 < δ) (L : ℕ) : 0 < min δ (1 / ((L : ℝ) + 1)) :=
  lt_min hδ (by positivity)

theorem lt_of_min_lt {δ x : ℝ} (L n : ℕ) (h : x < min δ (1 / ((L : ℝ) + 1)) * n) : x < δ * n :=
  h.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n))

theorem cor_largeAbelian (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k) (δ : ℝ)
    (hδ : 0 < δ) (L : ℕ) :
    ∃ (n : ℕ) (A : Fin k → Matrix (Fin n) (Fin n) F), L < n ∧ (∀ i, IsUnit (A i)) ∧
      (∀ i j, ((A i * A j - A j * A i).rank : ℝ) < δ * n) ∧
      ∀ (n' : ℕ) (B : Fin k → Matrix (Fin n') (Fin n') F), (∀ i j, B i * B j = B j * B i) →
        ∃ i, (n : ℝ) / (644 * 10 ^ 13) ≤ padDist (A i) (B i) := by
  obtain ⟨n, A, hn, hu, hc, hfar⟩ := B0174.R0440.{u} F k hk _ (min_pos_of_pos hδ L)
  refine ⟨n, A, ?_, hu, fun i j => lt_of_min_lt L n (hc i j), hfar⟩
  by_contra hL
  rw [not_lt] at hL
  obtain ⟨i, hi⟩ := hfar n A fun i j => sub_eq_zero.mp (eq_zero_of_rank_lt hL _ δ (hc i j))
  rw [padDist_self, Nat.cast_zero] at hi
  have h1 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := div_pos h1 (by norm_num : (0 : ℝ) < 644 * 10 ^ 13)
  linarith

theorem cor_largePresentation (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k)
    (S : Type) [Fintype S] (rels : Set (FreeGroup S)) (hrels : rels.Finite)
    (hψ : Nonempty (PresentedGroup rels ≃* Multiplicative (Fin k → ℤ))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ L : ℕ,
      ∃ (n : ℕ) (A : S → Matrix.GeneralLinearGroup (Fin n) F), L < n ∧
        (∀ r ∈ rels, ((((FreeGroup.lift A r : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F) - 1).rank : ℝ) < δ * n) ∧
        ∀ (n' : ℕ) (B : S → Matrix.GeneralLinearGroup (Fin n') F),
          (∀ r ∈ rels, FreeGroup.lift B r = 1) →
            ∃ s, ε * n ≤
              padDist (A s : Matrix (Fin n) (Fin n) F) (B s : Matrix (Fin n') (Fin n') F) := by
  obtain ⟨ε, hε, h⟩ := B0174.R0441.{u} F k hk S rels hrels hψ
  refine ⟨ε, hε, fun δ hδ L => ?_⟩
  obtain ⟨n, A, hn, hrel, hfar⟩ := h _ (min_pos_of_pos hδ L)
  refine ⟨n, A, ?_, fun r hr => lt_of_min_lt L n (hrel r hr), hfar⟩
  by_contra hL
  rw [not_lt] at hL
  obtain ⟨s, hs⟩ := hfar n A fun r hr =>
    Units.val_eq_one.mp (sub_eq_zero.mp (eq_zero_of_rank_lt hL _ δ (hrel r hr)))
  rw [padDist_self, Nat.cast_zero] at hs
  have : (0 : ℝ) < ε * n := mul_pos hε (by exact_mod_cast hn)
  linarith

def AlgebraRankObstructionLarge (F : Type u) [Field F] (R : Type u) [CommRing R] [Algebra F R] :
    Prop :=
  ∀ (g r : ℕ) (P : Fin r → FreeAlgebra F (Fin g)) (φ : FreeAlgebra F (Fin g) →ₐ[F] R),
    Function.Surjective φ → TwoSidedIdeal.ker φ = relIdeal P →
      ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ L : ℕ,
        ∃ (n : ℕ) (A : Fin g → Matrix (Fin n) (Fin n) F),
          L < n ∧ (∀ j, ((FreeAlgebra.lift F A (P j)).rank : ℝ) < δ * n) ∧
          ∀ (m : ℕ) (B : Fin g → Matrix (Fin m) (Fin m) F),
            (∀ j, FreeAlgebra.lift F B (P j) = 0) → ∃ i, ε * n ≤ padDist (A i) (B i)

theorem algebraRankObstructionLarge {F : Type u} [Field F] {R : Type u} [CommRing R]
    [Algebra F R] (h : AlgebraRankObstruction F R) : AlgebraRankObstructionLarge F R := by
  intro g r P φ hφ hker
  obtain ⟨ε, hε, h'⟩ := h g r P φ hφ hker
  refine ⟨ε, hε, fun δ hδ L => ?_⟩
  obtain ⟨n, A, hn, hP, hfar⟩ := h' _ (min_pos_of_pos hδ L)
  refine ⟨n, A, ?_, fun j => lt_of_min_lt L n (hP j), hfar⟩
  by_contra hL
  rw [not_lt] at hL
  obtain ⟨i, hi⟩ := hfar n A fun j => eq_zero_of_rank_lt hL _ δ (hP j)
  rw [padDist_self, Nat.cast_zero] at hi
  have : (0 : ℝ) < ε * n := mul_pos hε (by exact_mod_cast hn)
  linarith

theorem cor_largeAlgebra :
    (∀ (F : Type u) [Field F] [CharZero F] (k : ℕ), 3 ≤ k →
      AlgebraRankObstructionLarge F (MvPolynomial (Fin k) F)) ∧
    ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R],
      3 ≤ ringKrullDim R → AlgebraRankObstructionLarge ℂ R := by
  refine ⟨fun F _ _ k hk => ?_, fun R _ _ _ hR => ?_⟩
  · exact algebraRankObstructionLarge (B0174.R0442.{u}.1 F k hk)
  · exact algebraRankObstructionLarge (B0174.R0442.{u}.2 R hR)

end P0060
