module

public import P0026.Admissible
public import P0026.Cut
public import P0026.Degenerate
public import P0026.PointMass
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace P0026

open Finset B0056
open scoped BigOperators ComplexConjugate

noncomputable section

theorem innerTwoFactorExponent_three_le (m : ℕ) (hm : 2 ≤ m) :
    (innerTwoFactorExponent 3 m : ℝ) ≤ 2120 * Real.logb 2 m := by
  have hL1 : largeFiberExponent m ≤ m + 1 := min_le_left _ _
  have hL2 : largeFiberExponent m ≤ 3 + 6 * Nat.log 2 m := min_le_right _ _
  have hE : innerTwoFactorExponent 3 m = 8 * (40 * largeFiberExponent m + 5) := by
    unfold innerTwoFactorExponent innerBound
    norm_num
  have hn1 : 0 < Nat.log 2 m := Nat.log_pos (by norm_num) hm
  have hlogb := natLog_le_logb m (by omega)
  rw [hE]
  rcases le_or_gt 5 (Nat.log 2 m) with h5 | h5
  · have hnat : 8 * (40 * largeFiberExponent m + 5) ≤ 2120 * Nat.log 2 m := by omega
    have hc : ((8 * (40 * largeFiberExponent m + 5) : ℕ) : ℝ) ≤ 2120 * (Nat.log 2 m : ℝ) := by
      exact_mod_cast hnat
    linarith
  rcases le_or_gt 18 m with h18 | h18
  · have hnat : 8 * (40 * largeFiberExponent m + 5) ≤ 8680 := by omega
    have hc : ((8 * (40 * largeFiberExponent m + 5) : ℕ) : ℝ) ≤ 8680 := by exact_mod_cast hnat
    have h1 : Real.logb 2 18 ≤ Real.logb 2 m :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast h18)
    have h3 : Real.logb 2 ((2 : ℝ) ^ 217) ≤ Real.logb 2 ((18 : ℝ) ^ 53) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h3
    push_cast at h3
    linarith
  have hnat : 8 * (40 * largeFiberExponent m + 5) ≤ 2120 * Nat.log 2 m := by
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m
    obtain ⟨k, hk⟩ : ∃ k, Nat.log 2 m = k := ⟨_, rfl⟩
    rw [hk] at hlt hL2 h5 hn1 ⊢
    interval_cases k <;> norm_num at hlt <;> omega
  have hc : ((8 * (40 * largeFiberExponent m + 5) : ℕ) : ℝ) ≤ 2120 * (Nat.log 2 m : ℝ) := by
    exact_mod_cast hnat
  linarith

theorem cor_admissible_three_inner (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, TwoFactorAdmissible 3 m C ∧ C ≤ 2120 * Real.logb 2 m := by
  refine ⟨innerTwoFactorExponent 3 m, ?_, innerTwoFactorExponent_three_le m hm⟩
  intro A B _ _ _ _ hA hB f hf δ hδ hδf
  obtain ⟨u, v, hu, hv, h⟩ := cor_two_factor_inner 3 m (by norm_num) A B hA hB f hf δ hδ hδf
  exact ⟨u, v, hu, hv, by rw [Real.rpow_natCast]; exact h⟩

theorem cor_admissible_log (s m : ℕ) (hs : 2 ≤ s) (hm : 2 ≤ m) :
    TwoFactorAdmissible s m ((2 : ℝ) ^ s * (480 * Real.logb 2 m) ^ (s - 2)) := by
  have hK : (factorBound m : ℝ) ≤ 480 * Real.logb 2 m := by
    have h1 : factorBound m ≤ 240 * (1 + Nat.log 2 m) := min_le_right _ _
    have h1' : (factorBound m : ℝ) ≤ 240 * (1 + (Nat.log 2 m : ℝ)) := by exact_mod_cast h1
    have h2 := natLog_le_logb m (by omega)
    have h3 := one_le_logb m hm
    linarith
  have hE : (twoFactorExponent s m : ℝ) ≤ (2 : ℝ) ^ s * (480 * Real.logb 2 m) ^ (s - 2) := by
    unfold twoFactorExponent
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hK _) (by positivity)
  intro A B _ _ _ _ hA hB f hf δ hδ hδf
  obtain ⟨u, v, hu, hv, h⟩ := cor_admissible s m hs (by omega) A B hA hB f hf δ hδ hδf
  exact ⟨u, v, hu, hv,
    (Real.rpow_le_rpow_of_exponent_ge hδ (cor_threshold_le_one s f hf δ hδf) hE).trans h⟩

theorem cor_sInf_admissible_ge (s m : ℕ) (hs : 2 ≤ s) (hm : 2 ≤ m) :
    (2 : ℝ) ^ s / (s + 1) ≤ sInf {C : ℝ | TwoFactorAdmissible s m C} := by
  have : NeZero m := ⟨by omega⟩
  have : Fact (1 < m) := ⟨by omega⟩
  refine le_csInf ⟨_, cor_admissible s m hs (by omega)⟩ fun C hC => ?_
  have hC' : TwoFactorAdmissible s m C := hC
  have : Nontrivial (ZMod m × Unit) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (ZMod m)
    exact ⟨⟨(x, ()), (y, ()), fun h => hxy (congrArg Prod.fst h)⟩⟩
  exact cor_point_mass_pair s (ZMod m) Unit C (hC' (ZMod m) Unit
    (fun a => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul])
    (fun _ _ _ => Subsingleton.elim _ _))

theorem norm_cubeProduct_le {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) (f : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (x : G) (h : Fin s → G) :
    ‖cubeProduct (fun _ => f) x h‖ ≤ ‖f x‖ * ∏ i, ‖f (x + h i)‖ := by
  classical
  set T : Finset (Fin s → Bool) :=
    insert (fun _ => false) (univ.image fun i : Fin s => fun j => decide (j = i)) with hTdef
  have h0 : (fun _ => false) ∉ univ.image fun i : Fin s => fun j => decide (j = i) := by
    intro hm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hm
    have := congrFun hi i
    simp at this
  have hT : ∏ ω ∈ T, ‖f (x + cubeSum ω h)‖ = ‖f x‖ * ∏ i, ‖f (x + h i)‖ := by
    rw [hTdef, prod_insert h0, prod_image]
    · congr 1
      · simp [cubeSum]
      · refine prod_congr rfl fun i _ => ?_
        have hc : cubeSum (fun j => decide (j = i)) h = h i := by simp [cubeSum]
        simp only [hc]
    · intro i _ j _ hij
      by_contra hne
      have := congrFun hij i
      simp [hne] at this
  calc ‖cubeProduct (fun _ => f) x h‖ = ∏ ω, ‖f (x + cubeSum ω h)‖ := by
        rw [cubeProduct, norm_prod]
        simp only [norm_conjPow]
    _ = (∏ ω ∈ univ \ T, ‖f (x + cubeSum ω h)‖) * ∏ ω ∈ T, ‖f (x + cubeSum ω h)‖ :=
        (prod_sdiff (subset_univ T)).symm
    _ = (∏ ω ∈ univ \ T, ‖f (x + cubeSum ω h)‖) * (‖f x‖ * ∏ i, ‖f (x + h i)‖) := by
        rw [hT]
    _ ≤ ‖f x‖ * ∏ i, ‖f (x + h i)‖ :=
        mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _))
          (prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ => hf _)

theorem expect_prod_apply {G : Type*} [Fintype G] (s : ℕ) (g : G → ℝ) :
    𝔼 h : Fin s → G, ∏ i, g (h i) = (𝔼 y, g y) ^ s := by
  induction s with
  | zero => simp only [Fin.prod_univ_zero, pow_zero, Fintype.expect_const]
  | succ s ih =>
    rw [expect_fin_cons, pow_succ']
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← Finset.mul_expect, ih]
    rw [Finset.expect_mul]

theorem norm_gowersAvg_le_expect_norm_pow {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : ‖gowersAvg s f‖ ≤ (𝔼 x, ‖f x‖) ^ (s + 1) := by
  calc ‖gowersAvg s f‖ ≤ 𝔼 x, 𝔼 h : Fin s → G, ‖cubeProduct (fun _ => f) x h‖ := by
        rw [gowersAvg, gowersInner]
        exact (RCLike.norm_expect_le (K := ℝ)).trans
          (Finset.expect_le_expect fun x _ => RCLike.norm_expect_le (K := ℝ))
    _ ≤ 𝔼 x, 𝔼 h : Fin s → G, ‖f x‖ * ∏ i, ‖f (x + h i)‖ :=
        Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun h _ =>
          norm_cubeProduct_le s f hf x h
    _ = 𝔼 x, ‖f x‖ * (𝔼 y, ‖f y‖) ^ s := by
        refine Finset.expect_congr rfl fun x _ => ?_
        have e1 := expect_prod_apply s (fun y => ‖f (x + y)‖)
        have e2 : 𝔼 y, ‖f (x + y)‖ = 𝔼 y, ‖f y‖ :=
          Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
        rw [← Finset.mul_expect]
        congr 1
        rw [← e2]
        exact e1
    _ = (𝔼 x, ‖f x‖) ^ (s + 1) := by rw [← Finset.expect_mul, pow_succ']

theorem gowersNorm_pow_le_expect_norm_pow {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ)
    (f : G → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : gowersNorm s f ^ 2 ^ s ≤ (𝔼 x, ‖f x‖) ^ (s + 1) := by
  have h2 : ((2 : ℝ) ^ s)⁻¹ = ((2 ^ s : ℕ) : ℝ)⁻¹ := by norm_num
  rw [gowersNorm_eq, h2, Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity)]
  exact norm_gowersAvg_le_expect_norm_pow s f hf

theorem mul_conj_div_norm (w : ℂ) : w * (conj w / (‖w‖ : ℂ)) = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · simp [hw]
  · have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
    rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
      mul_div_assoc, div_self hn, mul_one]

theorem cor_trivial_factor_phase (A B : Type) [AddCommGroup A] [Fintype A] [AddCommGroup B]
    [Fintype B] (hA : ∀ a : A, 1 • a = 0) (f : A × B → ℂ) :
    ∃ (u : A → ℂ) (v : B → ℂ), (∀ a, ‖u a‖ ≤ 1) ∧ (∀ b, ‖v b‖ ≤ 1) ∧
      ‖𝔼 z : A × B, f z * u z.1 * v z.2‖ = 𝔼 z, ‖f z‖ := by
  have := cor_trivial_first_factor A hA
  refine ⟨fun _ => 1, fun b => conj (f (0, b)) / (‖f (0, b)‖ : ℂ), fun _ => by simp,
    fun b => ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self_le_one _
  · have hz : ∀ z : A × B, f z * 1 * (conj (f (0, z.2)) / (‖f (0, z.2)‖ : ℂ)) =
        ((‖f z‖ : ℝ) : ℂ) := by
      intro z
      obtain ⟨a, b⟩ := z
      obtain rfl : a = 0 := Subsingleton.elim _ _
      rw [mul_one]
      exact mul_conj_div_norm (f (0, b))
    show ‖𝔼 z : A × B, f z * 1 * (conj (f (0, z.2)) / (‖f (0, z.2)‖ : ℂ))‖ = _
    simp only [hz]
    rw [← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.expect_nonneg fun _ _ => norm_nonneg _)]

theorem cor_trivial_factor (s : ℕ) :
    TwoFactorAdmissible s 1 ((2 : ℝ) ^ s / (s + 1)) ∧
      ∀ C : ℝ, TwoFactorAdmissible s 1 C → (2 : ℝ) ^ s / (s + 1) ≤ C := by
  refine ⟨?_, fun C hC => ?_⟩
  · intro A B _ _ _ _ hA _ f hf δ hδ hδf
    obtain ⟨u, v, hu, hv, h⟩ := cor_trivial_factor_phase A B hA f
    refine ⟨u, v, hu, hv, ?_⟩
    rw [h]
    have h1 : δ ^ 2 ^ s ≤ (𝔼 z, ‖f z‖) ^ (s + 1) :=
      (pow_le_norm_gowersAvg s f δ hδ hδf).trans (norm_gowersAvg_le_expect_norm_pow s f hf)
    have hX : 0 ≤ 𝔼 z, ‖f z‖ := Finset.expect_nonneg fun _ _ => norm_nonneg _
    have hs : (0 : ℝ) < s + 1 := by positivity
    refine (Real.rpow_le_rpow_iff (Real.rpow_nonneg hδ.le _) hX hs).1 ?_
    have e1 : (2 : ℝ) ^ s = ((2 ^ s : ℕ) : ℝ) := by norm_num
    have e2 : (s : ℝ) + 1 = ((s + 1 : ℕ) : ℝ) := by norm_num
    rw [← Real.rpow_mul hδ.le, div_mul_cancel₀ _ hs.ne', e1, Real.rpow_natCast, e2,
      Real.rpow_natCast]
    exact h1
  · have : Nontrivial (Unit × ZMod 2) :=
      ⟨⟨((), 0), ((), 1), fun h => absurd (congrArg Prod.snd h) (by decide)⟩⟩
    exact cor_point_mass_pair s Unit (ZMod 2) C (hC Unit (ZMod 2) (fun _ => Subsingleton.elim _ _)
      (fun b b' hb => by simpa using hb))

end

end P0026
