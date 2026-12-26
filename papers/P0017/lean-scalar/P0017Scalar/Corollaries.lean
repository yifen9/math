module

public import P0017Scalar.Theorems

public section

universe u

namespace P0017Scalar

open B0073 Filter Topology
open scoped ENNReal

theorem ofReal_inv_le_div {a b : ℝ≥0∞} {x : ℝ} (ha : a = 1) (hb : b ≤ ENNReal.ofReal x) :
    ENNReal.ofReal x⁻¹ ≤ a / b := by
  rw [ha, one_div]
  rcases le_or_gt x 0 with hx | hx
  · rw [ENNReal.ofReal_of_nonpos hx, nonpos_iff_eq_zero] at hb
    rw [hb, ENNReal.inv_zero]
    exact le_top
  · rw [ENNReal.ofReal_inv_of_pos hx]
    exact ENNReal.inv_le_inv.mpr hb

theorem cor_degree_three_separation :
    B0083.Statements.CharacteristicSeparationDegreeThree.{u} := by
  intro p hp
  have := Fact.mk hp
  obtain ⟨N, hN⟩ := thm_scalar_separation_degree_three.{u} p
  refine ⟨N, fun k => 1152 / (k : ℝ), 6, 186 + 48 * (Real.log p / Real.log 2), by norm_num,
    tendsto_const_div_atTop_nhds_zero_nat 1152, fun k hk => ?_⟩
  obtain ⟨hs, hc, hcap, hl, hdeg, hge, hle, -, hchar, hzero, hflow⟩ := hN k hk
  exact ⟨hs, hc, hcap, hl, hdeg, hge, hle, fun K _ _ => ⟨(hchar K).1, 1, one_pos, (hchar K).2⟩,
    hzero, hflow⟩

theorem cor_scalar_ratio : ∀ (p : ℕ) [Fact p.Prime], ∃ N : ℕ → Network, ∀ k, 2 ≤ k →
    (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
    (N k).HasLeafTerminals ∧
    (∀ v, (Finset.univ.filter fun e =>
      ((N k).ends e).1 = v ∨ ((N k).ends e).2 = v).card ≤ 3) ∧
    (N k).AchievesRate (ZMod p) 1 1 ∧
    (∀ (K L : Type u) [Field K] [CharP K p] [Field L] [CharZero L],
      ENNReal.ofReal ((k + 3) / (3 + 1152 / k)) ≤
        (N k).linearCodingCapacity K / (N k).linearCodingCapacity L) ∧
    ∀ (K : Type u) [Field K] [CharP K p],
      ENNReal.ofReal ((k + 3) / (3 + 1152 / k)) ≤
        (N k).linearCodingCapacity K / (N k).fractionalFlowRate := by
  intro p _
  obtain ⟨N, hN⟩ := thm_scalar_separation_degree_three.{u} p
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hs, hc, hcap, hl, hdeg, -, -, hz, hchar, hzero, hflow⟩ := hN k hk
  refine ⟨hs, hc, hcap, hl, hdeg, hz, fun K L _ _ _ _ => ?_, fun K _ _ => ?_⟩
  · have h := ofReal_inv_le_div (hchar K).1 (hzero L)
    rwa [inv_div] at h
  · have h := ofReal_inv_le_div (hchar K).1 hflow
    rwa [inv_div] at h

theorem cor_first_primes_ratio : ∀ n : ℕ, 1 ≤ n → ∃ N : Network, N.IsSimple ∧
    (∀ e, N.cap e = 1) ∧ N.HasLeafTerminals ∧
    (∀ v, (Finset.univ.filter fun e => (N.ends e).1 = v ∨ (N.ends e).2 = v).card ≤ 3) ∧
    ∀ (K K' : Type u) [Field K] [Field K'], (∃ i < n, CharP K (Nat.nth Nat.Prime i)) →
      CharZero K' →
      (2 : ℝ≥0∞) ^ n ≤ N.linearCodingCapacity K / N.linearCodingCapacity K' ∧
      (2 : ℝ≥0∞) ^ n ≤ N.linearCodingCapacity K / N.fractionalFlowRate := by
  intro n hn
  obtain ⟨N, hs, hcap, hl, hdeg, hflow, hK⟩ := thm_first_primes_scalar.{u} n hn
  refine ⟨N, hs, hcap, hl, hdeg, fun K K' _ _ hp h0 => ?_⟩
  have key : ∀ x : ℝ≥0∞, x ≤ (2 ^ n)⁻¹ → (2 : ℝ≥0∞) ^ n ≤ 1 / x := fun x hx => by
    rw [one_div, ← inv_inv ((2 : ℝ≥0∞) ^ n)]
    exact ENNReal.inv_le_inv.mpr hx
  rw [((hK K).1 hp).1]
  exact ⟨key _ ((hK K').2 h0), key _ hflow⟩

theorem cor_round_capacity_eq (N : Network) (F : Type u) [Field F] :
    B0126.Network.roundCapacity N F = N.linearCodingCapacity F :=
  (thm_round_capacity.{u}).1 N F

theorem cor_round_not_attained : ∃ N : Network, (∀ e, N.cap e = 1) ∧ Fintype.card N.S = 1 ∧
    ∀ (F : Type u) [Field F], B0126.Network.roundCapacity N F = 1 ∧ N.AchievesRate F 1 1 ∧
      ∀ k T, 0 < T → B0126.Network.RoundAchievesRate N F k T → (k : ℝ≥0∞) / T < 1 := by
  obtain ⟨N, hcap, hS, hN⟩ := (thm_round_capacity.{u}).2
  refine ⟨N, hcap, hS, fun F _ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN F
  refine ⟨((thm_round_capacity.{u}).1 N F).trans h1, h2, fun k T hT h => ?_⟩
  have hkT : (k : ℝ≥0∞) < 1 * T := by
    rw [one_mul]
    exact_mod_cast h3 k T hT h
  exact ENNReal.div_lt_of_lt_mul hkT

theorem loglog_eq {B ν : ℝ} (hν : 1 < ν) :
    B = (12 + (B * (ν / Real.log ν) - 12)) * Real.log ν / ν := by
  have h0 : ν ≠ 0 := (by linarith : (0 : ℝ) < ν).ne'
  have hl : Real.log ν ≠ 0 := (Real.log_pos hν).ne'
  calc B = B * (ν / Real.log ν * Real.log ν / ν) := by
        rw [div_mul_cancel₀ _ hl, div_self h0, mul_one]
    _ = (12 + (B * (ν / Real.log ν) - 12)) * Real.log ν / ν := by ring

theorem cor_log_ratio_loglog : ∀ p : ℕ, p.Prime → ∃ (N : ℕ → Network) (η : ℕ → ℝ),
    Tendsto η atTop (𝓝 0) ∧ ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      (∀ (K : Type u) [Field K] [CharP K p], (N k).linearCodingCapacity K = 1) ∧
      (∀ (K : Type u) [Field K] [CharZero K], (N k).linearCodingCapacity K ≤
        ENNReal.ofReal ((12 + η k) * Real.log (Real.log (Fintype.card (N k).V)) /
          Real.log (Fintype.card (N k).V))) ∧
      (N k).fractionalFlowRate ≤
        ENNReal.ofReal ((12 + η k) * Real.log (Real.log (Fintype.card (N k).V)) /
          Real.log (Fintype.card (N k).V)) := by
  intro p hp
  obtain ⟨N, -, h2, hN⟩ := thm_log_ratio.{u} p hp
  have hη := h2.sub_const (12 : ℝ)
  rw [sub_self] at hη
  refine ⟨N, _, hη, fun k hk => ?_⟩
  obtain ⟨hs, hc, hcap, hl, hge, hchar, hzero, hflow⟩ := hN k hk
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h3 := B0126.LogRatio.half_le_log_two
  have h4 := B0126.LogRatio.log_two_le_log hk
  have h5 : 0 ≤ ((k : ℝ) - 2) * Real.log k := mul_nonneg (by linarith) (by linarith)
  have h6 : (k : ℝ) * Real.log k = ((k : ℝ) - 2) * Real.log k + 2 * Real.log k := by ring
  have hν : 1 < Real.log (Fintype.card (N k).V) := by linarith
  have hB := loglog_eq (B := (3 + 88 / Real.log k) / (k + 3)) hν
  exact ⟨hs, hc, hcap, hl, fun K _ _ => (hchar K).1,
    fun K _ _ => (hzero K).trans_eq (congrArg ENNReal.ofReal hB),
    hflow.trans_eq (congrArg ENNReal.ofReal hB)⟩

end P0017Scalar
