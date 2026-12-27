module

public import P0026.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace P0026

open Finset B0056
open scoped BigOperators

noncomputable section

def TwoFactorAdmissible (s m : ℕ) (C : ℝ) : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B],
    (∀ a : A, m • a = 0) → Function.Injective (fun b : B => m • b) →
    ∀ f : A × B → ℂ, (∀ z, ‖f z‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ gowersNorm s f →
      ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
        δ ^ C ≤ ‖𝔼 z : A × B, f z * u z.1 * v z.2‖

theorem cor_admissible (s m : ℕ) (hs : 2 ≤ s) (hm : 0 < m) :
    TwoFactorAdmissible s m (twoFactorExponent s m) := by
  intro A B _ _ _ _ hA hB f hf δ hδ hδf
  obtain ⟨u, v, hu, hv, h⟩ := thm_two_factor s m hs hm A B hA hB f hf δ hδ hδf
  exact ⟨u, v, hu, hv, by rw [Real.rpow_natCast]; exact h⟩

theorem natLog_le_logb (m : ℕ) (hm : 0 < m) : (Nat.log 2 m : ℝ) ≤ Real.logb 2 m := by
  have h := Nat.pow_log_le_self 2 hm.ne'
  have h' : ((2 : ℝ) ^ Nat.log 2 m) ≤ m := by exact_mod_cast h
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h'
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h2

theorem one_le_logb (m : ℕ) (hm : 2 ≤ m) : 1 ≤ Real.logb 2 m := by
  have h : ((2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h
  rwa [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at h2

theorem twoFactorExponent_three_le (m : ℕ) (hm : 2 ≤ m) :
    (twoFactorExponent 3 m : ℝ) ≤ 3840 * Real.logb 2 m := by
  have hK : factorBound m ≤ 240 * (1 + Nat.log 2 m) := min_le_right _ _
  have hE : twoFactorExponent 3 m ≤ 1920 * (1 + Nat.log 2 m) := by
    unfold twoFactorExponent
    rw [show 2 ^ 3 * factorBound m ^ (3 - 2) = 8 * factorBound m by norm_num]
    omega
  have hE' : (twoFactorExponent 3 m : ℝ) ≤ 1920 * (1 + (Nat.log 2 m : ℝ)) := by
    exact_mod_cast hE
  have h1 := natLog_le_logb m (by omega)
  have h2 := one_le_logb m hm
  linarith

theorem cor_admissible_three (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, TwoFactorAdmissible 3 m C ∧ C ≤ 3840 * Real.logb 2 m :=
  ⟨_, cor_admissible 3 m (by norm_num) (by omega), twoFactorExponent_three_le m hm⟩

end

end P0026
