module

public import B0154

@[expose] public section

namespace P0050

open Finset Real Classical B0154

noncomputable section

theorem cor_general_scales (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ α : ℝ, 0 < α ∧
      ((∀ R₀ : ℝ, ∃ R ≥ R₀, LinearDeficitLaw C c R) → ∀ N₀ : ℕ, ∃ N ≥ N₀,
        RuzsaSzemerediGraph N ((N : ℝ) ^ (c ^ 2 / (512 * (C + 1) * (2 * C + 1)))) (α * N)) ∧
      ((∃ R₀ : ℝ, ∀ R ≥ R₀, LinearDeficitLaw C c R) → ∃ N₀ : ℕ, ∀ N ≥ N₀,
        RuzsaSzemerediGraph N ((N : ℝ) ^ (c ^ 2 / (512 * (C + 1) * (2 * C + 1)))) (α * N)) := by
  obtain ⟨α, R₀, hα, H⟩ := R0376 C c hC hc
  set b := 16 * (C + 1) * (2 * C + 1) / c with hbdef
  have hb : 0 < b := by rw [hbdef]; positivity
  refine ⟨α, hα, fun hlaw N₀ => ?_, fun hlaw => ?_⟩
  · obtain ⟨R, hR, hL⟩ := hlaw (max R₀ (N₀ / b))
    have h3 := H R (le_trans (le_max_left _ _) hR) hL
    refine ⟨⌈exp (b * R)⌉₊, ?_, h3⟩
    have h1 : (N₀ : ℝ) / b ≤ R := le_trans (le_max_right _ _) hR
    have h2 : (N₀ : ℝ) ≤ R * b := (div_le_iff₀ hb).1 h1
    have h4 : b * R + 1 ≤ exp (b * R) := add_one_le_exp _
    have h5 : exp (b * R) ≤ ⌈exp (b * R)⌉₊ := Nat.le_ceil _
    have h6 : (N₀ : ℝ) ≤ ⌈exp (b * R)⌉₊ := by linarith
    exact_mod_cast h6
  · obtain ⟨R₁, hR₁⟩ := hlaw
    refine ⟨⌈exp (b * max R₀ R₁)⌉₊, fun N hN => ?_⟩
    have hN' : exp (b * max R₀ R₁) ≤ N := le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
    have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos _) hN'
    have hlog : b * max R₀ R₁ ≤ log N := by
      have := log_le_log (exp_pos _) hN'
      rwa [log_exp] at this
    have hR : max R₀ R₁ ≤ log N / b := by
      rw [le_div_iff₀ hb]
      linarith
    have h3 := H (log N / b) (le_trans (le_max_left _ _) hR)
      (hR₁ _ (le_trans (le_max_right _ _) hR))
    have he : ⌈exp (b * (log N / b))⌉₊ = N := by
      rw [mul_div_cancel₀ _ hb.ne', exp_log hNpos, Nat.ceil_natCast]
    simp only [he] at h3
    exact h3

theorem cor_deficit_le_condEntropy {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : IsLaw μ) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) :
    ingletonDeficit μ U V A B + condMutualInfo μ U A V + condMutualInfo μ U B V ≤
      condEntropy μ U V := by
  have hU := imageFactorization_eq_iff U
  have hV := imageFactorization_eq_iff V
  have hA := imageFactorization_eq_iff A
  have hB := imageFactorization_eq_iff B
  rw [ingletonDeficit_congr hμ.1 hU hV hA hB, condMutualInfo_congr hμ.1 hU hA hV,
    condMutualInfo_congr hμ.1 hU hB hV, condEntropy_congr hμ.1 hU hV]
  refine (ingletonDeficit_add_le_sum_mul_posteriorLogRatio μ (imageFactorization U)
    (imageFactorization V) (imageFactorization A) (imageFactorization B) hμ).trans ?_
  rw [← sum_mul_condSelfInfo hμ.1]
  exact sum_mul_le_pos hμ.1 fun ω hω => posteriorLogRatio_le_condSelfInfo μ _ _ _ _ hμ.1 hω

theorem cor_feasible {C c R : ℝ} (hR : 0 < R) (h : LinearDeficitLaw C c R) : c ≤ C := by
  obtain ⟨Ω, _, μ, S₁, S₂, S₃, S₄, U, V, A, B, hμ, -, hΔ, -, hK⟩ := h
  have h1 := cor_deficit_le_condEntropy hμ U V A B
  have h2 := condEntropy_le_log_of_card_le μ U V hμ hK
  rw [log_exp] at h2
  have h3 := condMutualInfo_nonneg hμ U A V
  have h4 := condMutualInfo_nonneg hμ U B V
  have h5 : c * R ≤ C * R := by linarith
  exact le_of_mul_le_mul_right h5 hR

theorem cor_exponent_small {C c R : ℝ} (hC : 0 < C) (hc : 0 < c) (hR : 0 < R)
    (h : LinearDeficitLaw C c R) : c ^ 2 / (512 * (C + 1) * (2 * C + 1)) < 1 / 1024 := by
  have hcC := cor_feasible hR h
  have hD : 0 < 512 * (C + 1) * (2 * C + 1) := by positivity
  rw [div_lt_div_iff₀ hD (by norm_num)]
  nlinarith [mul_le_mul hcC hcC hc.le hC.le]

def LinearDeficitLawSwap (C c R : ℝ) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (S₁ S₂ S₃ S₄ : Type)
    (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄),
    IsLaw μ ∧ ErrorTermsLE μ U V A B C ∧ c * R ≤ ingletonDeficit μ U V A B ∧
      condEntropy μ U V ≤ C * R ∧
      ∀ u, (((univ.filter fun ω => U ω = u ∧ 0 < μ ω).image V).card : ℝ) ≤ exp (C * R)

theorem ingletonDeficit_swap {Ω S₁ S₂ S₃ S₄ : Type} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (U : Ω → S₁) (V : Ω → S₂) (A : Ω → S₃) (B : Ω → S₄) :
    ingletonDeficit μ V U A B = ingletonDeficit μ U V A B := by
  have e1 : entropy μ (fun ω => (V ω, U ω)) = entropy μ (fun ω => (U ω, V ω)) :=
    entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq]; exact and_comm
  have e2 : ∀ {T : Type} (W : Ω → T), entropy μ (fun ω => (V ω, U ω, W ω)) =
      entropy μ (fun ω => (U ω, V ω, W ω)) := fun W =>
    entropy_congr hμ fun ω ω' _ _ => by simp only [Prod.mk.injEq]; tauto
  unfold ingletonDeficit mutualInfo condMutualInfo
  rw [e1, e2 A, e2 B]
  ring

theorem cor_general_swap : ∀ C c : ℝ, 0 < C → 0 < c → ∃ α R₀ : ℝ, 0 < α ∧
    ∀ R ≥ R₀, LinearDeficitLawSwap C c R →
      let N := ⌈exp (16 * (C + 1) * (2 * C + 1) / c * R)⌉₊
      RuzsaSzemerediGraph N ((N : ℝ) ^ (c ^ 2 / (512 * (C + 1) * (2 * C + 1)))) (α * N) := by
  intro C c hC hc
  obtain ⟨α, R₀, hα, H⟩ := R0376 C c hC hc
  refine ⟨α, R₀, hα, fun R hR hlaw => ?_⟩
  obtain ⟨Ω, hΩ, μ, S₁, S₂, S₃, S₄, U, V, A, B, hμ, hE, hΔ, hH, hK⟩ := hlaw
  obtain ⟨e1, e2, e3, e4⟩ := hE
  refine H R hR ⟨Ω, hΩ, μ, S₂, S₁, S₃, S₄, V, U, A, B, hμ, ⟨e2, e1, e4, e3⟩, ?_, hH, hK⟩
  rw [ingletonDeficit_swap hμ.1]
  exact hΔ

end

end P0050
