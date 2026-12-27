module

public import P0025.Theorems

@[expose] public section

namespace P0025

open B0060 B0060.Statements
open scoped ComplexOrder

theorem norm_comm_proj_le_half {𝒜 : Type*} [CStarAlgebra 𝒜] {P Q : 𝒜} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) : ‖P * Q - Q * P‖ ≤ 1 / 2 := by
  have hunit : ∀ {E : 𝒜}, IsStarProjection E → ‖E + E - 1‖ ≤ 1 := by
    intro E hE
    have hs : star (E + E - 1) = E + E - 1 := by
      rw [star_sub, star_add, hE.isSelfAdjoint.star_eq, star_one]
    have hsq : star (E + E - 1) * (E + E - 1) = 1 := by
      rw [hs]
      have hi : E * E = E := hE.isIdempotentElem.eq
      calc (E + E - 1) * (E + E - 1) = (E * E + E * E + E * E + E * E) - (E + E + E + E) + 1 := by
            noncomm_ring
        _ = 1 := by rw [hi]; abel
    have h1 : ‖(1 : 𝒜)‖ ≤ 1 := IsStarProjection.norm_le 1 (IsStarProjection.one 𝒜)
    have h2 : ‖E + E - 1‖ * ‖E + E - 1‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, hsq]
      exact h1
    nlinarith [norm_nonneg (E + E - 1)]
  have hU := hunit hP
  have hV := hunit hQ
  have hid : (P + P - 1) * (Q + Q - 1) - (Q + Q - 1) * (P + P - 1) =
      (4 : ℂ) • (P * Q - Q * P) := by
    rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    noncomm_ring
  have hle : ‖(P + P - 1) * (Q + Q - 1) - (Q + Q - 1) * (P + P - 1)‖ ≤ 2 := by
    calc _ ≤ ‖(P + P - 1) * (Q + Q - 1)‖ + ‖(Q + Q - 1) * (P + P - 1)‖ := norm_sub_le _ _
      _ ≤ ‖P + P - 1‖ * ‖Q + Q - 1‖ + ‖Q + Q - 1‖ * ‖P + P - 1‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1 * 1 + 1 * 1 := by
          gcongr
      _ = 2 := by norm_num
  rw [hid, norm_smul] at hle
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at hle
  linarith

theorem maxComm_le_half {σ : Signature} {X A : Struct σ} {orac : Bool} {𝒜 : Type*}
    [CStarAlgebra 𝒜] {p : X.Dom → A.Dom → 𝒜} (hp : IsQHom orac X A p) : maxComm p ≤ 1 / 2 :=
  maxComm_le p (by norm_num) fun x a y b => norm_comm_proj_le_half (hp.proj x a) (hp.proj y b)

theorem maxComm_eq_zero_mat_one {α β : Type} [Fintype α] [Fintype β]
    (p : α → β → CStarMatrix (Fin 1) (Fin 1) ℂ) : maxComm p = 0 := by
  refine le_antisymm (maxComm_le p le_rfl fun x a y b => ?_) (maxComm_nonneg p)
  have hc : p x a * p y b = p y b * p x a := by
    ext i j
    fin_cases i
    fin_cases j
    simp [CStarMatrix.mul_apply, mul_comm]
  rw [hc, sub_self, norm_zero]

end P0025
