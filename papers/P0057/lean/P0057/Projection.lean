module

public import P0057.Theorems

@[expose] public section

namespace P0057

open B0156 Matrix Finset
open scoped MatrixOrder ComplexOrder

lemma eq_one_of_idempotent {ι : Type} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M * M = M)
    {v : ι → ℂ} (hv : v ≠ 0) {c : ℂ} (h : M *ᵥ v = c • v) (hc : c ≠ 0) : c = 1 := by
  have h1 : M *ᵥ (M *ᵥ v) = M *ᵥ v := by rw [mulVec_mulVec, hM]
  rw [h, mulVec_smul, h, smul_smul] at h1
  have h2 : (c * c - c) • v = 0 := by rw [sub_smul, h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact mul_left_cancel₀ hc ((sub_eq_zero.mp h3).trans (mul_one c).symm)
  · exact absurd h3 hv

lemma vecMulVec_star_mulVec (p : Fin 2 → ℂ) :
    vecMulVec p (star p) *ᵥ p = (star p ⬝ᵥ p) • p := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem cor_projection_not_below (M : TwoQubitMatrix) (hM : M * M = M) (ε : ℝ) (hε : 0 < ε) :
    ¬ BelowThreshold M ε := by
  rintro (⟨hpd, a, b, hab, hlt⟩ | ⟨p, B, a, b, hp, hB, hab, hlt, hMeq⟩)
  · obtain ⟨v, hv, hva⟩ := hab.2.2.1
    obtain ⟨u, hu, hub⟩ := hab.2.2.2
    have ha := pos_of_posDef_of_eigen hpd hv hva
    have hb := pos_of_posDef_of_eigen hpd hu hub
    have ha1 : (a : ℂ) = 1 := eq_one_of_idempotent hM hv hva (by exact_mod_cast ha.ne')
    have hb1 : (b : ℂ) = 1 := eq_one_of_idempotent hM hu hub (by exact_mod_cast hb.ne')
    have hab' : a = b := by exact_mod_cast ha1.trans hb1.symm
    subst hab'
    nlinarith [mul_pos hε (pow_pos ha 2)]
  · obtain ⟨v, hv, hva⟩ := hab.2.2.1
    obtain ⟨u, hu, hub⟩ := hab.2.2.2
    have ha := pos_of_posDef_of_eigen hB hv hva
    have hb := pos_of_posDef_of_eigen hB hu hub
    have hc : star p ⬝ᵥ p ≠ 0 := fun h => by
      have := re_dotProduct_star_self_pos hp
      rw [h, Complex.zero_re] at this
      exact lt_irrefl 0 this
    have key : ∀ (x : Fin 2 → ℂ) (d : ℝ), x ≠ 0 → 0 < d → B *ᵥ x = (d : ℂ) • x →
        (star p ⬝ᵥ p) * d = 1 := by
      intro x d hx hd hBx
      have hd' : (star p ⬝ᵥ p) * d ≠ 0 := mul_ne_zero hc (by exact_mod_cast hd.ne')
      rcases hMeq with hMeq | hMeq
      · refine eq_one_of_idempotent hM (kronVector_ne_zero hp hx) ?_ hd'
        rw [hMeq, kronecker_mulVec_kronVector, vecMulVec_star_mulVec, hBx, kronVector_smul]
      · refine eq_one_of_idempotent hM (kronVector_ne_zero hx hp) ?_ hd'
        rw [hMeq, kronecker_mulVec_kronVector, vecMulVec_star_mulVec, hBx, kronVector_smul,
          mul_comm]
    have h1 := key v a hv ha hva
    have h2 := key u b hu hb hub
    have hab' : a = b := by exact_mod_cast mul_left_cancel₀ hc (h1.trans h2.symm)
    subst hab'
    nlinarith [mul_pos hε (pow_pos ha 2)]

theorem cor_projection (M : TwoQubitMatrix) (hM : M.PosSemidef) (h0 : M ≠ 0) (hP : M * M = M)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ H : Finset (Fin n × Fin n), DistinctPairs H →
      ∃ w, IsSparsifier M H 1 w ε ∧ ∃ H' : Finset (Fin n × Fin n), DistinctPairs H' ∧
        NonRedundant M H' ∧ (supportCard H w : ℝ) ≤ C * Real.log (2 * n) ^ 7 * H'.card :=
  (thm_nonredundancy M hM h0 ε hε0 hε1).1 (cor_projection_not_below M hP ε hε0)

end P0057
