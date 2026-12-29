module

public import P0044.Transfer
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Asymptotics.Defs

@[expose] public section

universe u

namespace P0044

open B0107 Filter Topology

noncomputable def minLinear (F : Type u) [Field F] (k b : ℕ) : ℕ :=
  sInf {ℓ | ∃ E : Message k (Fin b → F) →ₗ[F] (Fin ℓ → F), Decodable ⇑E}

theorem exists_linear_decodable (F : Type u) [Field F] (k b : ℕ) :
    ∃ E : Message k (Fin b → F) →ₗ[F] (Fin (b * 2 ^ (k + 1)) → F), Decodable ⇑E := by
  obtain ⟨E, -, hE⟩ := linear_upper_bound F k b
  have hcard : Fintype.card ((Fin (k + 1) → ZMod 2) × Fin b) = b * 2 ^ (k + 1) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin,
      mul_comm]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨LinearMap.funLeft F F e ∘ₗ E, ?_⟩
  show Decodable ((fun v => v ∘ e) ∘ ⇑E)
  exact decodable_comp hE (fun v => v ∘ e) (fun w => w ∘ e.symm) fun v => by
    funext p
    simp

theorem cor_minLinear (F : Type u) [Field F] (k b : ℕ) :
    (b * 2 ^ (k + 1) : ℝ) / (2 * k + 1) ≤ minLinear F k b ∧ minLinear F k b ≤ b * 2 ^ (k + 1) ∧
      ∃ E : Message k (Fin b → F) →ₗ[F] (Fin (minLinear F k b) → F), Decodable ⇑E := by
  have hmem : ∃ E : Message k (Fin b → F) →ₗ[F] (Fin (minLinear F k b) → F), Decodable ⇑E :=
    Nat.sInf_mem (s := {ℓ | ∃ E : Message k (Fin b → F) →ₗ[F] (Fin ℓ → F), Decodable ⇑E})
      ⟨_, exists_linear_decodable F k b⟩
  refine ⟨?_, Nat.sInf_le (exists_linear_decodable F k b), hmem⟩
  obtain ⟨E, hE⟩ := hmem
  have h := linear_lower_bound F k b _ E hE
  have h' : ((b * 2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 * k + 1) * minLinear F k b : ℕ) := by
    exact_mod_cast h
  push_cast at h'
  rw [div_le_iff₀ (by positivity)]
  linarith

def copyMap (F : Type u) [Field F] (k : ℕ) : Message k (Fin 1 → F) →ₗ[F] Message k F where
  toFun z x i := z x i 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sideInformation_copyMap (F : Type u) [Field F] {k : ℕ} (y : Point k)
    (z : Message k (Fin 1 → F)) :
    sideInformation y (copyMap F k z) = fun x i j => sideInformation y z x i j 0 := by
  funext x i j
  unfold sideInformation
  split_ifs <;> rfl

theorem cor_linear_one_copy (F : Type u) [Field F] (k ℓ : ℕ) (E : Message k F →ₗ[F] (Fin ℓ → F))
    (hE : Decodable ⇑E) : (2 : ℝ) ^ (k + 1) / (2 * k + 1) ≤ ℓ := by
  obtain ⟨D, hD⟩ := hE
  have h := linear_lower_bound F k 1 ℓ (E ∘ₗ copyMap F k)
    ⟨fun y s e _ => D y (fun x i j => s x i j 0) e, fun y z => by
      funext c
      have hc : c = 0 := Subsingleton.elim c 0
      subst hc
      show D y (fun x i j => sideInformation y z x i j 0) (E (copyMap F k z)) = z y 0 0
      rw [← sideInformation_copyMap]
      exact hD y (copyMap F k z)⟩
  have h' : ((1 * 2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 * k + 1) * ℓ : ℕ) := by exact_mod_cast h
  push_cast at h'
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem quadratic_lt_iff (k : ℕ) : (2 * k + 1) * (2 * k + 2) < 2 ^ (k + 1) ↔ 7 ≤ k := by
  constructor
  · intro h
    by_contra hk
    have hk' := not_le.mp hk
    interval_cases k <;> norm_num at h
  · intro hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ]
      nlinarith

theorem cor_linear_exceeds_iff (k : ℕ) :
    (2 * k + 2 : ℝ) < 2 ^ (k + 1) / (2 * k + 1) ↔ 7 ≤ k := by
  rw [lt_div_iff₀ (by positivity), ← quadratic_lt_iff, ← Nat.cast_lt (α := ℝ)]
  push_cast
  constructor <;> intro h <;> nlinarith

theorem cor_linear_longer (F : Type u) [Field F] (k ℓ : ℕ) (hk : 7 ≤ k)
    (E : Message k F →ₗ[F] (Fin ℓ → F)) (hE : Decodable ⇑E) : 2 * k + 2 < ℓ := by
  have h1 := cor_linear_one_copy F k ℓ E hE
  have h2 := (cor_linear_exceeds_iff k).2 hk
  exact_mod_cast h2.trans_le h1

theorem cor_linear_ratio (F : Type u) [Field F] (k ℓ : ℕ) (E : Message k F →ₗ[F] (Fin ℓ → F))
    (hE : Decodable ⇑E) :
    (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2)) ≤ ℓ / (2 * k + 2) := by
  have h := cor_linear_one_copy F k ℓ E hE
  rw [div_mul_eq_div_div]
  gcongr

theorem cor_ratio_tendsto :
    Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2))) atTop atTop := by
  have h0 : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 / 2 ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two
  have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (k + 1)) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun k : ℕ => 4 * (((k + 1 : ℕ) : ℝ) ^ 2 / 2 ^ (k + 1))) atTop (𝓝 0) := by
    have := h1.const_mul 4
    rwa [mul_zero] at this
  have h2 : Tendsto (fun k : ℕ => ((2 * k + 1) * (2 * k + 2) : ℝ) / 2 ^ (k + 1)) atTop
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => Set.mem_Ioi.2 ?_⟩
    · refine squeeze_zero (fun k => by positivity) (fun k => ?_) h3
      rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
      have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      push_cast
      nlinarith
    · positivity
  refine h2.inv_tendsto_nhdsGT_zero.congr fun k => ?_
  simp only [Pi.inv_apply, inv_div]

theorem cor_ratio_receivers (k : ℕ) (u : ℝ) (hu : u = 2 ^ (2 * k + 1)) :
    (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2)) =
      √(2 * u) / (Real.logb 2 u * (Real.logb 2 u + 1)) := by
  have hl : Real.logb 2 u = 2 * k + 1 := by
    rw [hu, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    push_cast
    ring
  have hs : √(2 * u) = 2 ^ (k + 1) := by
    rw [hu, show (2 : ℝ) * 2 ^ (2 * k + 1) = (2 ^ (k + 1)) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hl, hs]
  ring

theorem cor_ratio_per_copy (F : Type u) [Field F] (k b : ℕ) (hb : 1 ≤ b) (u : ℝ)
    (hu : u = 2 ^ (2 * k + 1)) :
    (b * 2 ^ (k + 1) : ℝ) / (2 * k + 1) ≤ minLinear F k b ∧
      (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2)) ≤ minLinear F k b / (b * (2 * k + 2)) ∧
      (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2)) =
        √(2 * u) / (Real.logb 2 u * (Real.logb 2 u + 1)) := by
  have h := (cor_minLinear F k b).1
  refine ⟨h, ?_, cor_ratio_receivers k u hu⟩
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hP : (0 : ℝ) < 2 * k + 1 := by positivity
  have hQ : (0 : ℝ) < 2 * k + 2 := by positivity
  rw [div_le_iff₀ hP] at h
  rw [div_le_div_iff₀ (by positivity) (mul_pos (by linarith) hQ)]
  have h2 := mul_le_mul_of_nonneg_right h hQ.le
  linarith

theorem sqrt_log_scale (k : ℕ) :
    √2 * Real.log 2 ^ 2 * (√((2 : ℝ) ^ (2 * k + 1)) / Real.log ((2 : ℝ) ^ (2 * k + 1)) ^ 2) =
      (2 : ℝ) ^ (k + 1) / (2 * k + 1) ^ 2 := by
  have hL : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hP : (0 : ℝ) < 2 * k + 1 := by positivity
  have hl : Real.log ((2 : ℝ) ^ (2 * k + 1)) = (2 * k + 1) * Real.log 2 := by
    rw [Real.log_pow]
    norm_num
  have hs : √((2 : ℝ) ^ (2 * k + 1)) = √2 * 2 ^ k := by
    rw [show (2 : ℝ) ^ (2 * k + 1) = 2 * (2 ^ k) ^ 2 by ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by positivity)]
  have h2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hPL : ((2 * k + 1 : ℝ) * Real.log 2) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_pos hP hL).ne'
  have hX := div_mul_cancel₀ (√2 * (2 : ℝ) ^ k) hPL
  rw [hl, hs, eq_div_iff (by positivity)]
  linear_combination √2 * hX + 2 ^ k * h2

theorem ratio_order_bounds (k : ℕ) (hk : 1 ≤ k) :
    3 / 4 * (√2 * Real.log 2 ^ 2 *
        (√((2 : ℝ) ^ (2 * k + 1)) / Real.log ((2 : ℝ) ^ (2 * k + 1)) ^ 2)) ≤
        (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2)) ∧
      (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2)) ≤
        √2 * Real.log 2 ^ 2 *
          (√((2 : ℝ) ^ (2 * k + 1)) / Real.log ((2 : ℝ) ^ (2 * k + 1)) ^ 2) := by
  rw [sqrt_log_scale]
  have hX : (0 : ℝ) < 2 ^ (k + 1) := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hP : (0 : ℝ) < 2 * k + 1 := by positivity
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hX.le hP.le) (sub_nonneg.2 hk')]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hX hP]

open Asymptotics in
theorem cor_ratio_order :
    (∀ k : ℕ, 1 ≤ k → ∀ u : ℝ, u = 2 ^ (2 * k + 1) →
      3 / 4 * (√2 * Real.log 2 ^ 2 * (√u / Real.log u ^ 2)) ≤
          (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2)) ∧
        (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2)) ≤
          √2 * Real.log 2 ^ 2 * (√u / Real.log u ^ 2)) ∧
      (fun k : ℕ => (2 : ℝ) ^ (k + 1) / ((2 * k + 1) * (2 * k + 2))) =Θ[atTop]
        fun k : ℕ => √((2 : ℝ) ^ (2 * k + 1)) / Real.log ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
  have hc : 0 < √2 * Real.log 2 ^ 2 :=
    mul_pos (Real.sqrt_pos.2 two_pos) (pow_pos (Real.log_pos one_lt_two) 2)
  refine ⟨fun k hk u hu => by subst hu; exact ratio_order_bounds k hk,
    IsBigO.antisymm (IsBigO.of_bound (√2 * Real.log 2 ^ 2) ?_)
      (IsBigO.of_bound (4 / (3 * (√2 * Real.log 2 ^ 2))) ?_)⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have h := (ratio_order_bounds k hk).2
    have hG : 0 ≤ √((2 : ℝ) ^ (2 * k + 1)) / Real.log ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
      positivity
    rw [Real.norm_of_nonneg hG, Real.norm_of_nonneg (by positivity)]
    exact h
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have h := (ratio_order_bounds k hk).1
    have hG : 0 ≤ √((2 : ℝ) ^ (2 * k + 1)) / Real.log ((2 : ℝ) ^ (2 * k + 1)) ^ 2 := by
      positivity
    rw [Real.norm_of_nonneg hG, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (mul_pos (by norm_num) hc)]
    linarith

end P0044
