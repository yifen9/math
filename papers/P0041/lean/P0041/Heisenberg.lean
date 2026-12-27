module

public import B0120

public section

namespace P0041

open Module Matrix B0120

theorem cor_rank_formula {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}
    (ψ : AddChar F K) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0) (c : Fin b → F)
    (A B : F → Matrix (Fin b) (Fin b) K) :
    (convolutionMatrix (heisenbergSum c A B)).rank =
      ∑ ρ, ∑ σ, (1 + ∑ x, ψ (ρ * x) • A x + ∑ y, ψ (σ * y) • B y).rank +
        Fintype.card F * ∑ l ∈ Finset.univ.erase 0,
          finrank K ↥(LinearMap.range (LinearMap.pi fun u =>
            (diagonal (fun i => ψ (l * c i)) + ∑ x, ψ (u * x) • A x).mulVecLin ∘ₗ
              LinearMap.proj u + ∑ y, (B y).mulVecLin ∘ₗ LinearMap.proj (u + l * y) :
            (F → Fin b → K) →ₗ[K] F → Fin b → K)) :=
  rank_convolutionMatrix_eq ψ hψ hq c A B

theorem cor_diagonal_field {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}
    (ψ : AddChar F K) (hψ : ψ ≠ 1) (hq : (Fintype.card F : K) ≠ 0) (c : Fin b → F)
    (hc : ∀ i, c i ≠ 0) (A B : F → Matrix (Fin b) (Fin b) K) :
    Fintype.card F ^ 3 * b ≤ 2 * (convolutionMatrix (heisenbergSum c A B)).rank :=
  diagonalShift_rank ψ hψ hq c hc A B

theorem cor_half {F K : Type*} [Field F] [Fintype F] [DecidableEq F] [Field K] {b : ℕ}
    (hF : ringChar F = 2) (hK : ringChar K ≠ 2) (c : Fin b → F) (hc : ∀ i, c i ≠ 0)
    (A B : F → Matrix (Fin b) (Fin b) K) :
    Fintype.card F ^ 3 * b ≤ 2 * (convolutionMatrix (heisenbergSum c A B)).rank := by
  have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero hK
  obtain ⟨ψ, hψ1, -⟩ := exists_sign_character (K := K) hF
  have hneg : (-1 : K) ≠ 1 := fun h => h2 (by linear_combination -h)
  have hψ : ψ ≠ 1 := fun h => hneg (by simpa [h] using hψ1.symm)
  have : CharP F 2 := ringChar.of_eq hF
  obtain ⟨n, -, hcard⟩ := FiniteField.card F 2
  have hq : (Fintype.card F : K) ≠ 0 := by
    rw [hcard]; push_cast; exact pow_ne_zero _ h2
  exact diagonalShift_rank ψ hψ hq c hc A B

theorem cor_half_implies_common : Statements.HeisenbergCommonShift := by
  intro F K _ _ _ _ b c A B hF hK hc
  have h := cor_half hF hK (fun _ => c) (fun _ => hc) A B
  set R := (convolutionMatrix (heisenbergSum (fun _ => c) A B)).rank
  set q := Fintype.card F
  refine ⟨h.trans (Nat.mul_le_mul_right R (by norm_num)), fun _ => ?_, fun hq => ?_⟩
  · calc 19 * q ^ 3 * b = 19 * (q ^ 3 * b) := by ring
      _ ≤ 19 * (2 * R) := Nat.mul_le_mul_left 19 h
      _ ≤ 56 * R := by omega
  · calc q ^ 4 * b = q * (q ^ 3 * b) := by ring
      _ ≤ q * (2 * R) := Nat.mul_le_mul_left q h
      _ = 2 * q * R := by ring
      _ ≤ (3 * q - 1) * R := Nat.mul_le_mul_right R (by have := hq; omega)

theorem cor_half_optimal (F : Type) [Field F] [Fintype F] [DecidableEq F] (hF : ringChar F = 2) :
    ∃ (c : Fin 1 → F) (A B : F → Matrix (Fin 1) (Fin 1) ℂ), (∀ i, c i ≠ 0) ∧
      2 * (convolutionMatrix (heisenbergSum c A B)).rank = Fintype.card F ^ 3 * 1 :=
  ⟨fun _ => 1, fun x => if x = 0 then -1 else 0, 0, fun _ => one_ne_zero, by
    rw [mul_one]; exact heisenbergDiagonalShiftSharp F 1 hF one_ne_zero⟩

end P0041
