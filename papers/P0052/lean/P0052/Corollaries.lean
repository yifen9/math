module

public import P0052.Integer
public import P0052.Families

@[expose] public section

namespace P0052

open B0163.Statements Matrix

universe u

theorem cor_modulus_div {k : Type*} [Field k] {Γ : Type*} [Group Γ] (C : ℕ) (hC : 1 ≤ C)
    (h : LinearRankStable k Γ C) (ε : ℝ) (hε : 0 < ε) (d : ℕ) (f : Γ → GL (Fin d) k)
    (hf : ∀ x y, (((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank : ℝ) ≤ ε / C * d) :
    ∃ ρ : Γ →* GL (Fin d) k, ∀ x, (((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℝ) ≤ ε * d := by
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hnn : (0 : ℝ) ≤ ε / C * d := by positivity
  set r := ⌊ε / C * d⌋₊
  obtain ⟨ρ, hρ⟩ := h d r f fun x y => Nat.le_floor (hf x y)
  refine ⟨ρ, fun x => ?_⟩
  have h1 : (r : ℝ) ≤ ε / C * d := Nat.floor_le hnn
  have h2 : ((((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℕ) : ℝ) ≤ (C : ℝ) * r := by
    exact_mod_cast hρ x
  have h3 : (C : ℝ) * (ε / C * d) = ε * d := by
    rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ hC0.ne']
  have h5 : (C : ℝ) * r ≤ C * (ε / C * d) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  linarith

theorem cor_modulus_zero {k : Type*} [Field k] {Γ : Type*} [Group Γ]
    (h : LinearRankStable k Γ 0) :
    ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ, 0 < ε → ∀ (d : ℕ) (f : Γ → GL (Fin d) k),
      (∀ x y, (((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank : ℝ) ≤ δ * d) →
      ∃ ρ : Γ →* GL (Fin d) k,
        ∀ x, (((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℝ) ≤ ε * d := by
  intro δ _ ε hε d f _
  obtain ⟨ρ, hρ⟩ := h d d f fun x y =>
    (Matrix.rank_le_card_width _).trans (by rw [Fintype.card_fin])
  refine ⟨ρ, fun x => ?_⟩
  have h1 := hρ x
  rw [zero_mul, Nat.le_zero] at h1
  rw [h1, Nat.cast_zero]
  positivity

theorem cor_int_normalised (k : Type u) [Field k] [IsAlgClosed k] :
    NormalisedUniformRankStable k (Multiplicative ℤ) ∧
      ∀ ε : ℝ, 0 < ε → ∀ (d : ℕ) (f : Multiplicative ℤ → GL (Fin d) k),
        (∀ x y, (((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank : ℝ) ≤
          ε / 49539 * d) →
        ∃ ρ : Multiplicative ℤ →* GL (Fin d) k,
          ∀ x, (((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℝ) ≤ ε * d := by
  have hL : LinearRankStable k (Multiplicative ℤ) 49538 :=
    linearRankStable_of_add_int (cor_free.{u, 0} k ℤ)
  have e : ((49538 : ℕ) : ℝ) + 1 = 49539 := by norm_num
  have key : ∀ ε : ℝ, 0 < ε → ∀ (d : ℕ) (f : Multiplicative ℤ → GL (Fin d) k),
      (∀ x y, (((f (x * y) : Matrix (Fin d) (Fin d) k) - f x * f y).rank : ℝ) ≤
        ε / 49539 * d) →
      ∃ ρ : Multiplicative ℤ →* GL (Fin d) k,
        ∀ x, (((f x : Matrix (Fin d) (Fin d) k) - ρ x).rank : ℝ) ≤ ε * d := by
    intro ε hε d f hf
    exact cor_modulus 49538 hL ε hε d f fun x y => by
      rw [e]
      exact hf x y
  exact ⟨fun ε hε => ⟨ε / 49539, by positivity, fun d _ f hf => key ε hε d f hf⟩, key⟩

end P0052
