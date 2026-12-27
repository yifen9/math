module

public import P0026.Defs

@[expose] public section

namespace P0026

open Finset B0056
open scoped BigOperators

noncomputable section

theorem cor_threshold_le_one {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (δ : ℝ) (hδf : δ ≤ gowersNorm s f) : δ ≤ 1 :=
  hδf.trans (gowersNorm_le_one s f hf)

theorem cor_two_factor_threshold_one (s m : ℕ) (hs : 2 ≤ s) (hm : 0 < m) (A B : Type)
    [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B] (hA : ∀ a : A, m • a = 0)
    (hB : Function.Injective (fun b : B => m • b)) (f : A × B → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1)
    (h1 : gowersNorm s f = 1) :
    ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
      ‖𝔼 z : A × B, f z * u z.1 * v z.2‖ = 1 := by
  obtain ⟨u, v, hu, hv, h⟩ := thm_two_factor s m hs hm A B hA hB f hf 1 one_pos h1.ge
  refine ⟨u, v, hu, hv, le_antisymm ?_ (by rwa [one_pow] at h)⟩
  exact norm_expect_le_one _ fun z => norm_mul_le_one (norm_mul_le_one (hf z) (hu _)) (hv _)

theorem cor_coprime_factor_threshold_one (n s : ℕ) (hn : 2 ≤ n) (hs : 2 ≤ s) (m : Fin n → ℕ)
    (hm : ∀ i, 0 < m i) (hcop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (A : Fin n → Type) [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    (hA : ∀ i, ∀ a : A i, m i • a = 0) (f : (∀ i, A i) → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (h1 : gowersNorm s f = 1) :
    ∃ u : ∀ i, A i → ℂ, (∀ i a, ‖u i a‖ ≤ 1) ∧ ‖𝔼 x, f x * ∏ i, u i (x i)‖ = 1 := by
  obtain ⟨u, hu, h⟩ := thm_coprime_factor n s hn hs m hm hcop A hA f hf 1 one_pos h1.ge
  refine ⟨u, hu, le_antisymm ?_ (by rwa [one_pow] at h)⟩
  exact norm_expect_le_one _ fun x =>
    norm_mul_le_one (hf x) (norm_prod_le_one _ _ fun i _ => hu i _)

theorem cor_exponents_order_two {n : ℕ} (m₀ : ℕ) (m : Fin n → ℕ) :
    twoFactorExponent 2 m₀ = 4 ∧ productExponent 2 m = 4 * (8 ^ n) ^ 3 := by
  refine ⟨by unfold twoFactorExponent; norm_num, ?_⟩
  unfold productExponent
  have h : ∀ i : Fin n, 2 ^ (2 + 1) * factorBound (m i) ^ (2 - 2) = 8 := fun i => by norm_num
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

theorem cor_trivial_first_factor (A : Type) [AddCommGroup A] (hA : ∀ a : A, 1 • a = 0) :
    Subsingleton A :=
  ⟨fun a b => (by simpa using hA a : a = 0).trans (by simpa using hA b : b = 0).symm⟩

end

end P0026
