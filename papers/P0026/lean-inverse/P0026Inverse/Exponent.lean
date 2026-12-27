module

public import P0026Inverse.Theorems
public import P0026Inverse.CutBound
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace P0026Inverse

open Finset B0056
open scoped BigOperators

noncomputable section

def IsAdmissibleExponent (s m : ℕ) (C : ℝ) : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [Fintype A] [AddCommGroup B] [Fintype B],
    (∀ a : A, m • a = 0) → Function.Injective (fun b : B => m • b) →
    ∀ f : A × B → ℂ, (∀ z, ‖f z‖ ≤ 1) → ∀ δ : ℝ, 0 < δ → δ ≤ gowersNorm s f →
      ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
        δ ^ C ≤ ‖𝔼 z : A × B, f z * u z.1 * v z.2‖

theorem nsmul_zmod_self (m : ℕ) (a : ZMod m) : m • a = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem injective_nsmul_zmod_succ (m : ℕ) :
    Function.Injective (fun b : ZMod (m + 1) => m • b) := by
  intro b b' h
  have hm : (m : ZMod (m + 1)) = -1 := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast ZMod.natCast_self (m + 1)
  have h' : (m : ZMod (m + 1)) * b = (m : ZMod (m + 1)) * b' := by
    rw [← nsmul_eq_mul, ← nsmul_eq_mul]
    exact h
  rw [hm, neg_one_mul, neg_one_mul] at h'
  exact neg_inj.1 h'

theorem cor_admissible_ge (s m : ℕ) (hs : 3 ≤ s) (hm : 0 < m) (C : ℝ)
    (hC : IsAdmissibleExponent s m C) : Real.logb 2 (((m : ℝ) + 1) / 2) / 2 ≤ C := by
  have : NeZero m := ⟨hm.ne'⟩
  refine thm_exponent m s hs C fun f hf hfn => ?_
  exact hC (ZMod m) (ZMod (m + 1)) (nsmul_zmod_self m) (injective_nsmul_zmod_succ m) f hf (1 / 2)
    (by norm_num) hfn

theorem logb_div_four_le (m : ℕ) (hm : 0 < m) :
    Real.logb 2 m / 4 ≤ Real.logb 2 (((m : ℝ) + 1) / 2) / 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) ≤ (((m : ℝ) + 1) / 2) * (((m : ℝ) + 1) / 2) := by
    nlinarith [sq_nonneg ((m : ℝ) - 1)]
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hm' h1
  have h3 : (((m : ℝ) + 1) / 2) ≠ 0 := by positivity
  rw [Real.logb_mul h3 h3] at h2
  linarith

theorem cor_admissible_ge_logb (s m : ℕ) (hs : 3 ≤ s) (hm : 0 < m) (C : ℝ)
    (hC : IsAdmissibleExponent s m C) : Real.logb 2 m / 4 ≤ C :=
  (logb_div_four_le m hm).trans (cor_admissible_ge s m hs hm C hC)

theorem cor_admissible_sInf (s m : ℕ) (hs : 3 ≤ s) (hm : 0 < m)
    (hne : {C : ℝ | IsAdmissibleExponent s m C}.Nonempty) :
    Real.logb 2 m / 4 ≤ Real.logb 2 (((m : ℝ) + 1) / 2) / 2 ∧
      Real.logb 2 (((m : ℝ) + 1) / 2) / 2 ≤ sInf {C : ℝ | IsAdmissibleExponent s m C} :=
  ⟨logb_div_four_le m hm, le_csInf hne fun C hC => cor_admissible_ge s m hs hm C hC⟩

theorem cor_prefactor (m : ℕ) [NeZero m] (s : ℕ) (hs : 3 ≤ s) (b C : ℝ) (hb : 0 < b)
    (h : ∀ f : ZMod m × ZMod (m + 1) → ℂ, (∀ z, ‖f z‖ ≤ 1) → 1 / 2 ≤ gowersNorm s f →
      ∃ (u : ZMod m → ℂ) (v : ZMod (m + 1) → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
        b * (1 / 2 : ℝ) ^ C ≤ ‖𝔼 z, f z * u z.1 * v z.2‖) :
    Real.logb 2 (((m : ℝ) + 1) / 2) / 2 + Real.logb 2 b ≤ C := by
  have key : (1 / 2 : ℝ) ^ (C - Real.logb 2 b) = b * (1 / 2 : ℝ) ^ C := by
    rw [Real.rpow_sub (by norm_num), one_div, Real.inv_rpow (by norm_num) (Real.logb 2 b),
      Real.rpow_logb (by norm_num) (by norm_num) hb, div_inv_eq_mul]
    ring
  have h1 := thm_exponent m s hs (C - Real.logb 2 b) fun f hf hfn => by
    obtain ⟨u, v, hu, hv, huv⟩ := h f hf hfn
    exact ⟨u, v, hu, hv, by rw [key]; exact huv⟩
  linarith

theorem cor_no_uniform_guarantee (s : ℕ) (hs : 3 ≤ s) (b : ℝ) (hb : 0 < b) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ [NeZero m] (f : ZMod m × ZMod (m + 1) → ℂ),
      (∀ z, f z = Complex.exp (2 * Real.pi * Complex.I * ((z.1.val * z.2.val : ℕ) : ℂ) / m)) →
        1 / 2 ≤ gowersNorm s f ∧
          ∀ (u : ZMod m → ℂ) (v : ZMod (m + 1) → ℂ), (∀ a, ‖u a‖ ≤ 1) → (∀ b, ‖v b‖ ≤ 1) →
            ‖𝔼 z, f z * u z.1 * v z.2‖ < b := by
  refine ⟨⌈2 / b ^ 2⌉₊, fun m hm _ f hf => ?_⟩
  obtain ⟨-, h2, h3⟩ := thm_phase m f hf
  refine ⟨h3 s hs, fun u v hu hv => (h2 u v hu hv).trans_lt ?_⟩
  have hb2 : 0 < b ^ 2 := by positivity
  have h4 : 2 / b ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [div_le_iff₀ hb2] at h4
  rw [Real.sqrt_lt' hb, div_lt_iff₀ (by positivity)]
  nlinarith

theorem exponent_ge_logb_sqrt (m : ℕ) [NeZero m] (s : ℕ) (hs : 3 ≤ s) (C : ℝ)
    (h : ∀ f : ZMod m × ZMod (m + 1) → ℂ, (∀ z, ‖f z‖ ≤ 1) → 1 / 2 ≤ gowersNorm s f →
      ∃ (u : ZMod m → ℂ) (v : ZMod (m + 1) → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
        (1 / 2 : ℝ) ^ C ≤ ‖𝔼 z, f z * u z.1 * v z.2‖) :
    Real.logb 2 (((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 3)) ≤ C := by
  let f : ZMod m × ZMod (m + 1) → ℂ := fun z =>
    Complex.exp (2 * Real.pi * Complex.I * ((z.1.val * z.2.val : ℕ) : ℂ) / m)
  have hf : ∀ z, f z = Complex.exp (2 * Real.pi * Complex.I * ((z.1.val * z.2.val : ℕ) : ℂ) / m) :=
    fun _ => rfl
  obtain ⟨h1, -, h3⟩ := thm_phase m f hf
  obtain ⟨u, v, hu, hv, huv⟩ := h f (fun z => (h1 z).le) (h3 s hs)
  have h4 := huv.trans (cor_cut_sharp m f hf u v hu hv)
  have h5 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h4
  rw [Real.logb_rpow_eq_mul_logb_of_pos (by norm_num), one_div, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num), ← inv_div, Real.logb_inv] at h5
  linarith

theorem cor_admissible_ge_sqrt (s m : ℕ) (hs : 3 ≤ s) (hm : 0 < m) (C : ℝ)
    (hC : IsAdmissibleExponent s m C) :
    Real.logb 2 (((m : ℝ) + 1) / Real.sqrt ((m : ℝ) + 3)) ≤ C := by
  have : NeZero m := ⟨hm.ne'⟩
  refine exponent_ge_logb_sqrt m s hs C fun f hf hfn => ?_
  exact hC (ZMod m) (ZMod (m + 1)) (nsmul_zmod_self m) (injective_nsmul_zmod_succ m) f hf (1 / 2)
    (by norm_num) hfn

theorem logb_three_halves_le (m : ℕ) (hm : 2 ≤ m) :
    Real.logb 2 (3 / 2) * Real.logb 2 m ≤ Real.logb 2 (((m : ℝ) + 1) / 2) := by
  have ha0 : 0 ≤ Real.logb 2 (3 / 2) := Real.logb_nonneg (by norm_num) (by norm_num)
  have e1 : Real.logb 2 ((3 / 2 : ℝ) ^ 3) = 3 * Real.logb 2 (3 / 2) := by
    rw [Real.logb_pow]
    norm_num
  have e2 : Real.logb 2 ((2 : ℝ) ^ 2) = 2 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have e3 : Real.logb 2 ((3 / 2 : ℝ) ^ 3) ≤ Real.logb 2 ((2 : ℝ) ^ 2) :=
    Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by norm_num)
  have ha3 : 3 * Real.logb 2 (3 / 2) ≤ 2 := e1.symm.trans_le (e3.trans_eq e2)
  have ha1 : Real.logb 2 (3 / 2) ≤ 2 / 3 := by linarith
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hB := rpow_one_add_le_one_add_mul_self (s := (m : ℝ) / 2 - 1) (by linarith) ha0
    (by linarith : Real.logb 2 (3 / 2) ≤ 1)
  have e4 : 1 + ((m : ℝ) / 2 - 1) = (m : ℝ) / 2 := by ring
  rw [e4] at hB
  have h2a : (2 : ℝ) ^ Real.logb 2 (3 / 2) = 3 / 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have e5 : (m : ℝ) = 2 * ((m : ℝ) / 2) := by ring
  have hmpow : (m : ℝ) ^ Real.logb 2 (3 / 2) = 3 / 2 * ((m : ℝ) / 2) ^ Real.logb 2 (3 / 2) := by
    calc (m : ℝ) ^ Real.logb 2 (3 / 2) = (2 * ((m : ℝ) / 2)) ^ Real.logb 2 (3 / 2) := by
          rw [← e5]
      _ = (2 : ℝ) ^ Real.logb 2 (3 / 2) * ((m : ℝ) / 2) ^ Real.logb 2 (3 / 2) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = _ := by rw [h2a]
  have key : (m : ℝ) ^ Real.logb 2 (3 / 2) ≤ ((m : ℝ) + 1) / 2 := by
    rw [hmpow]
    nlinarith [mul_nonneg (sub_nonneg.2 ha1) (by linarith : (0 : ℝ) ≤ (m : ℝ) / 2 - 1)]
  have hm0 : (0 : ℝ) < m := by linarith
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos hm0 _) key
  rwa [Real.logb_rpow_eq_mul_logb_of_pos hm0] at h

theorem cor_admissible_ge_three_halves (s m : ℕ) (hs : 3 ≤ s) (hm : 2 ≤ m) (C : ℝ)
    (hC : IsAdmissibleExponent s m C) : Real.logb 2 (3 / 2) * Real.logb 2 m / 2 ≤ C := by
  have h1 := cor_admissible_ge s m hs (by omega) C hC
  have h2 := logb_three_halves_le m hm
  linarith

end

end P0026Inverse
