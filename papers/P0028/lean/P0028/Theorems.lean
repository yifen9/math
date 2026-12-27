module

public import B0039

public section

namespace P0028

open B0039 B0039.Statements

theorem thm_sofic_gaussian_action : SoficGaussianAction := B0039.R0088

theorem thm_sofic_proper_actions : SoficProperActions := B0039.R0089

theorem thm_sofic_fixed_points : SoficFixedPoints := B0039.R0090

theorem not_gaussian_conclusion_of_lt_one {K : ℝ} (hK : K < 1) :
    ¬ ∀ (Γ : Type) [Group Γ] [Countable Γ], IsSofic Γ →
      ∀ (ι : Type) [Countable ι] (s : ι → Γ) (c : ι → ℝ),
        Subgroup.closure (Set.range s) = ⊤ → (∀ i, 1 ≤ c i) →
        Summable (fun i => (2 : ℝ) ^ (1 - c i)) → ∑' i, (2 : ℝ) ^ (1 - c i) ≤ 1 / 2 →
        ∃ (X : HadamardSpace) (_ : TopologicalSpace.SeparableSpace X) (ρ : Γ →* (X ≃ᵢ X))
          (o : X), (∀ i, dist o (ρ (s i) o) ^ 2 ≤ c i) ∧
          Summable (fun g => (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2)) ∧
          ∑' g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) ≤ (2 : ℝ) ^ K := by
  intro h
  have hk0 : (0 : ℝ) ≤ max K 0 := le_max_right _ _
  have hk1 : max K 0 < 1 := max_lt hK one_pos
  have hKk : K ≤ max K 0 := le_max_left _ _
  obtain ⟨m, hm⟩ := exists_nat_gt (3 * max K 0 / (1 - max K 0))
  have hm' : 3 * max K 0 < (m : ℝ) * (1 - max K 0) := by
    rwa [div_lt_iff₀ (by linarith)] at hm
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  have hcard : Fintype.card (Multiplicative (ZMod (2 ^ m))) = 2 ^ m := by
    rw [Fintype.card_multiplicative, ZMod.card]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpow : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have hadm : ∑' _ : Multiplicative (ZMod (2 ^ m)), (2 : ℝ) ^ (1 - ((m : ℝ) + 2)) ≤ 1 / 2 := by
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hpow,
      ← Real.rpow_add two_pos, show (m : ℝ) + (1 - ((m : ℝ) + 2)) = -1 by ring, Real.rpow_neg_one]
    norm_num
  obtain ⟨X, -, ρ, o, hs, -, hsum⟩ := h (Multiplicative (ZMod (2 ^ m)))
    (isSofic_of_residuallyFinite _) (Multiplicative (ZMod (2 ^ m))) id (fun _ => (m : ℝ) + 2)
    (by rw [Set.range_id, Subgroup.closure_univ])
    (fun _ => by show (1 : ℝ) ≤ (m : ℝ) + 2; linarith) Summable.of_finite hadm
  rw [tsum_fintype] at hsum
  have hlow : ∑ _ : Multiplicative (ZMod (2 ^ m)), (2 : ℝ) ^ (-max K 0 * ((m : ℝ) + 2)) ≤
      ∑ g, (2 : ℝ) ^ (-K * dist o (ρ g o) ^ 2) := by
    refine Finset.sum_le_sum fun g _ => Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have hg : dist o (ρ g o) ^ 2 ≤ (m : ℝ) + 2 := hs g
    have hd0 : 0 ≤ dist o (ρ g o) ^ 2 := sq_nonneg _
    have h1 : K * dist o (ρ g o) ^ 2 ≤ max K 0 * dist o (ρ g o) ^ 2 :=
      mul_le_mul_of_nonneg_right hKk hd0
    have h2 : max K 0 * dist o (ρ g o) ^ 2 ≤ max K 0 * ((m : ℝ) + 2) :=
      mul_le_mul_of_nonneg_left hg hk0
    linarith
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, hpow,
    ← Real.rpow_add two_pos] at hlow
  have hup : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ max K 0 := Real.rpow_le_rpow_of_exponent_le one_le_two hKk
  have hlt : (2 : ℝ) ^ max K 0 < (2 : ℝ) ^ ((m : ℝ) + -max K 0 * ((m : ℝ) + 2)) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
  linarith

end P0028
