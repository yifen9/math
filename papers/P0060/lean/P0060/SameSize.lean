module

public import P0060.Basic

public section

namespace P0060

open B0174.Statements

universe u

theorem cor_sameSizeRational (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ T X Y : Matrix (Fin (11 * (p - 1) * (p ^ 2 + p))) (Fin (11 * (p - 1) * (p ^ 2 + p))) ℚ,
      IsUnit T ∧ IsUnit X ∧ IsUnit Y ∧ X * Y = Y * X ∧ T * Y = Y * T ∧
      (T * X - X * T).rank = 2 * (p ^ 2 + p) ∧
      ∀ (F : Type u) [Field F] [CharZero F]
        (T' X' Y' : Matrix (Fin (11 * (p - 1) * (p ^ 2 + p)))
          (Fin (11 * (p - 1) * (p ^ 2 + p))) F),
        T' * X' = X' * T' → T' * Y' = Y' * T' →
          (11 * (p - 1) * (p ^ 2 + p) : ℝ) / (644 * 10 ^ 13) ≤
            ((max (T.map (algebraMap ℚ F) - T').rank
              (max (X.map (algebraMap ℚ F) - X').rank (Y.map (algebraMap ℚ F) - Y').rank) : ℕ) :
                ℝ) := by
  obtain ⟨T, X, Y, -, -, -, hT, hX, hY, -, -, hXY, hTY, hr, hfar⟩ := B0174.R0439.{u} p hp hp2
  refine ⟨T, X, Y, hT, hX, hY, hXY, hTY, hr, ?_⟩
  intro F _ _ T' X' Y' h1 h2
  have h := hfar F _ T' X' Y' h1 h2
  rwa [padDist_same, padDist_same, padDist_same] at h

theorem cor_sameSizePresentation (F : Type u) [Field F] [CharZero F] (k : ℕ) (hk : 3 ≤ k)
    (S : Type) [Fintype S] (rels : Set (FreeGroup S)) (hrels : rels.Finite)
    (hψ : Nonempty (PresentedGroup rels ≃* Multiplicative (Fin k → ℤ))) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (n : ℕ) (A : S → Matrix.GeneralLinearGroup (Fin n) F), 0 < n ∧
        (∀ r ∈ rels, ((((FreeGroup.lift A r : Matrix.GeneralLinearGroup (Fin n) F) :
          Matrix (Fin n) (Fin n) F) - 1).rank : ℝ) < δ * n) ∧
        ∀ B : S → Matrix.GeneralLinearGroup (Fin n) F, (∀ r ∈ rels, FreeGroup.lift B r = 1) →
          ∃ s, ε * n ≤ (((A s : Matrix (Fin n) (Fin n) F) - (B s : Matrix (Fin n) (Fin n) F)).rank
            : ℝ) := by
  obtain ⟨ε, hε, h⟩ := B0174.R0441.{u} F k hk S rels hrels hψ
  refine ⟨ε, hε, fun δ hδ => ?_⟩
  obtain ⟨n, A, hn, hrel, hfar⟩ := h δ hδ
  refine ⟨n, A, hn, hrel, fun B hB => ?_⟩
  obtain ⟨s, hs⟩ := hfar n B hB
  rw [padDist_same] at hs
  exact ⟨s, hs⟩

theorem cor_sameSizeInteger (δ : ℝ) (hδ : 0 < δ) (K : ℕ)
    (hK : 44 * (2 * (⌈1 / δ⌉₊ + 4)) * (129600 * (2 * (⌈1 / δ⌉₊ + 4))) ≤ K) :
    ∃ T X Y : Matrix (Fin K) (Fin K) ℤ, (∃ σ : Equiv.Perm (Fin K), T = σ.permMatrix ℤ) ∧
      (X - 1) ^ 5 = 0 ∧ (Y - 1) ^ 5 = 0 ∧ X * Y = Y * X ∧ T * Y = Y * T ∧
      ((T * X - X * T).rank : ℝ) ≤ δ * K ∧
      ∀ (F : Type u) [Field F] [CharZero F] (T' X' Y' : Matrix (Fin K) (Fin K) F),
        T' * X' = X' * T' → T' * Y' = Y' * T' →
          (K : ℝ) / (31 * 10 ^ 16) ≤ ((max (T.map (Int.castRingHom F) - T').rank
            (max (X.map (Int.castRingHom F) - X').rank (Y.map (Int.castRingHom F) - Y').rank) :
              ℕ) : ℝ) := by
  obtain ⟨T, X, Y, hT, -, -, hX5, hY5, -, hXY, hTY, hr, hfar⟩ := B0174.R0443.{u} δ hδ K hK
  refine ⟨T, X, Y, hT, hX5, hY5, hXY, hTY, hr, ?_⟩
  intro F _ _ T' X' Y' h1 h2
  have h := hfar F _ T' X' Y' h1 h2
  rwa [padDist_same, padDist_same, padDist_same] at h

theorem cor_sameSizeHeight (r : ℕ) (hr : 3 ≤ r) (τ : ℝ) (hτ : 0 < τ) (δ : ℝ) (hδ : 0 < δ)
    (L : ℕ) :
    ∃ (K : ℕ) (C : Fin r → Matrix (Fin K) (Fin K) ℤ),
      L < K ∧ (∀ i, IsUnit (C i) ∧ (C i).IsTotallyUnimodular) ∧
      (∀ i j, ((C i * C j - C j * C i).rank : ℝ) ≤ δ * K) ∧
      (∀ i, B0034.Statements.graphHeight ((C i).map (algebraMap ℤ ℚ)) ≤
        (Real.log 2 / 2 + τ) * K) ∧
      ∀ (F : Type u) [Field F] [CharZero F] (C' : Fin r → Matrix (Fin K) (Fin K) F),
        (∀ i j, C' i * C' j = C' j * C' i) →
        ∃ i, min 1 (2 * τ / Real.log (3 / 2)) / (155 * 10 ^ 15) * K ≤
          (((C i).map (Int.castRingHom F) - C' i).rank : ℝ) := by
  obtain ⟨K, C, hL, hu, hc, hh, hfar⟩ := B0174.R0444.{u}.2 r hr τ hτ δ hδ L
  refine ⟨K, C, hL, hu, hc, hh, ?_⟩
  intro F _ _ C' hC'
  obtain ⟨i, hi⟩ := hfar F K C' hC'
  rw [padDist_same] at hi
  exact ⟨i, hi⟩

end P0060
