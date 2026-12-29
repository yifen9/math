module

public import P0044.Transfer
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace P0044

open B0107 Filter Asymptotics

noncomputable def minBits (k : ℕ) : ℕ :=
  sInf {ℓ | ∃ E : Message k (ZMod 2) → Fin ℓ → ZMod 2, Decodable E}

theorem cor_bits_strict (k ℓ : ℕ) (E : Message k (ZMod 2) → Fin ℓ → ZMod 2)
    (hE : Decodable E) : (k + 1 : ℝ) - Real.logb 2 (2 * k + 1) < ℓ :=
  (code_lower_bound_bits k ℓ E hE).2

theorem exists_decodable_bits (k : ℕ) :
    ∃ E : Message k (ZMod 2) → Fin (2 * k + 2) → ZMod 2, Decodable E := by
  obtain ⟨hcard, -, hdec, -⟩ := quadratic_broadcast k
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨(fun v => v ∘ e.symm) ∘ quadraticBroadcast (k := k), ?_⟩
  exact decodable_comp hdec (fun v => v ∘ e.symm) (fun w => w ∘ e) fun v => by
    funext o
    simp

theorem minBits_spec (k : ℕ) :
    ∃ E : Message k (ZMod 2) → Fin (minBits k) → ZMod 2, Decodable E :=
  Nat.sInf_mem (s := {ℓ | ∃ E : Message k (ZMod 2) → Fin ℓ → ZMod 2, Decodable E})
    ⟨_, exists_decodable_bits k⟩

theorem minBits_le (k : ℕ) : minBits k ≤ 2 * k + 2 :=
  Nat.sInf_le (exists_decodable_bits k)

theorem le_minBits (k : ℕ) : Real.logb 2 (1 + 2 ^ (k + 1) / (2 * k + 1)) ≤ minBits k := by
  obtain ⟨E, hE⟩ := minBits_spec k
  exact (code_lower_bound_bits k _ E hE).1

theorem minBits_strict (k : ℕ) : (k + 1 : ℝ) - Real.logb 2 (2 * k + 1) < minBits k := by
  obtain ⟨E, hE⟩ := minBits_spec k
  exact cor_bits_strict k _ E hE

theorem cor_minBits_bounds (k : ℕ) :
    Real.logb 2 (1 + 2 ^ (k + 1) / (2 * k + 1)) ≤ minBits k ∧ minBits k ≤ 2 * k + 2 ∧
      ∃ E : Message k (ZMod 2) → Fin (minBits k) → ZMod 2, Decodable E :=
  ⟨le_minBits k, minBits_le k, minBits_spec k⟩

theorem eventually_logb_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (2 + ε) * Real.logb 2 (2 * k + 1) ≤ ε * (k + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < ε * Real.log 2 / (2 * (2 + ε)) := by positivity
  have htend : Tendsto (fun k : ℕ => (2 * k + 1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun k => by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually (Real.isLittleO_log_id_atTop.bound hc)] with k hk
  simp only [id, Real.norm_eq_abs] at hk
  have hpos : (0 : ℝ) < 2 * k + 1 := by positivity
  rw [abs_of_pos hpos] at hk
  have hc' : (2 + ε) * (ε * Real.log 2 / (2 * (2 + ε))) = ε * Real.log 2 / 2 := by
    field_simp
  unfold Real.logb
  rw [mul_div_assoc', div_le_iff₀ hlog2]
  calc (2 + ε) * Real.log (2 * k + 1)
      ≤ (2 + ε) * (ε * Real.log 2 / (2 * (2 + ε)) * (2 * k + 1)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) (by positivity)
    _ = ε * Real.log 2 / 2 * (2 * k + 1) := by rw [← mul_assoc, hc']
    _ ≤ ε * (k + 1) * Real.log 2 := by nlinarith [mul_pos hε hlog2]

theorem cor_minBits_ratio (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (2 * k + 2 : ℝ) ≤ (2 + ε) * minBits k := by
  filter_upwards [eventually_logb_le ε hε] with k hk
  have h := mul_lt_mul_of_pos_left (minBits_strict k) (by linarith : (0 : ℝ) < 2 + ε)
  nlinarith

theorem cor_minBits_theta :
    (fun k : ℕ => (minBits k : ℝ)) =Θ[atTop] fun k : ℕ => (k : ℝ) := by
  refine IsBigO.antisymm (IsBigO.of_bound 4 ?_) (IsBigO.of_bound 2 ?_)
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have h1 : (minBits k : ℝ) ≤ 2 * k + 2 := by exact_mod_cast minBits_le k
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  · filter_upwards [cor_minBits_ratio 1 one_pos] with k hk
    have h0 : (0 : ℝ) ≤ minBits k := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0]
    linarith

theorem cor_minBits_one :
    minBits 1 = 2 ∧ ∃ E : Message 1 (ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2), Decodable ⇑E := by
  refine ⟨le_antisymm ?_ ?_, linear_broadcast_dimension_three⟩
  · obtain ⟨E, hE⟩ := linear_broadcast_dimension_three
    exact Nat.sInf_le ⟨⇑E, hE⟩
  · by_contra h
    have h1 : (minBits 1 : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp (not_le.mp h)
    have h2 : Real.logb 2 (7 / 3) ≤ minBits 1 := by
      convert le_minBits 1 using 2
      norm_num
    have h3 : Real.logb 2 (7 / 3) ≤ Real.logb 2 2 := by
      rw [Real.logb_self_eq_one one_lt_two]
      linarith
    rw [Real.logb_le_logb one_lt_two (by norm_num) (by norm_num)] at h3
    norm_num at h3

end P0044
