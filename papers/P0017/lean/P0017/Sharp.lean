module

public import P0017.Separation

public section

universe u

namespace P0017

open B0073 B0073.Construction Filter Topology

section

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem card_coreEdge_le_sharp (hk : 2 ≤ k) :
    ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) : ℝ) ≤
      (3 + 768 / k) * Fintype.card (Demand p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [card_coreBaseEdge hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have h8 := eight_mul_earlyCount hp hk
  have hAD := earlyCount_add_degreeBound hp hk
  have hM := middleCount_le hp hk
  have hDs := degreeBound_add_one_le hp hk
  have hs := cube_le_baseOrder (k := k) hp
  have hL := le_two_mul_pathLength (k := k)
  have hL' : 2 * pathLength k ≤ k + 5 := by unfold pathLength; omega
  have hqe := fieldOrder_eq (p := p) (k := k)
  have hMq : middleCount p k + 2 * earlyCount p k = fieldOrder p k := by
    unfold middleCount lateStart; omega
  have hA1 : 1 ≤ earlyCount p k := by omega
  have hdel : earlyCount p k * (earlyCount p k - 1) * fiberSize p k ≤
      fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have : earlyCount p k * (earlyCount p k - 1) ≤ fieldOrder p k * fieldOrder p k :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  push_cast [Nat.cast_sub hdel, Nat.cast_sub hA1]
  have hκ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have r8 : (fieldOrder p k : ℝ) + 8 ≤ 8 * (earlyCount p k : ℝ) := by exact_mod_cast h8
  have rM : (middleCount p k : ℝ) ≤ 2 * (degreeBound p k : ℝ) + 1 := by exact_mod_cast hM
  have rDs : (degreeBound p k : ℝ) + 1 ≤ (k : ℝ) * (baseOrder p k : ℝ) := by exact_mod_cast hDs
  have rs : (k : ℝ) ^ 3 ≤ (baseOrder p k : ℝ) := by exact_mod_cast hs
  have rL : 2 * (pathLength k : ℝ) ≤ (k : ℝ) + 5 := by exact_mod_cast hL'
  have rq : (fieldOrder p k : ℝ) = (baseOrder p k : ℝ) * (baseOrder p k : ℝ) := by
    exact_mod_cast hqe
  have rMq : (middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ) = (fieldOrder p k : ℝ) := by
    exact_mod_cast hMq
  set q : ℝ := (fieldOrder p k : ℝ)
  set a : ℝ := (earlyCount p k : ℝ)
  set m : ℝ := (middleCount p k : ℝ)
  set l : ℝ := (pathLength k : ℝ)
  set d : ℝ := (degreeBound p k : ℝ)
  set s : ℝ := (baseOrder p k : ℝ)
  set h : ℝ := (fiberSize p k : ℝ)
  set κ : ℝ := (k : ℝ)
  have hm0 : 0 ≤ m := by positivity
  have hl0 : 0 ≤ l := by positivity
  have hh0 : 0 ≤ h := by positivity
  have hd0 : 0 ≤ d := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hq0 : 0 ≤ q := by positivity
  have S1 : q * q + 4 * m * a * l ≤ 4 * (a * (a - 1)) + 2 * q * (m + 1) * (l + 1) := by
    have e : q * q = 4 * (a * (a - 1)) + m * (q + 2 * a) + 4 * a := by
      rw [← rMq]; ring
    nlinarith [mul_le_mul_of_nonneg_left (show 2 * a ≤ q by linarith) hm0,
      mul_le_mul_of_nonneg_left (show 2 * a ≤ q by linarith) (mul_nonneg hm0 hl0),
      mul_nonneg hq0 hl0]
  have S5 : m + 1 ≤ 2 * κ * s := by linarith
  have S6 : l + 1 ≤ 3 * κ := by linarith
  have S7 : κ * (2 * q * (m + 1) * (l + 1)) ≤ 12 * (q * q) := by
    have h1 : (m + 1) * (l + 1) ≤ (2 * κ * s) * (3 * κ) :=
      mul_le_mul S5 S6 (by linarith) (by positivity)
    have h2 : κ * (2 * q * ((2 * κ * s) * (3 * κ))) = 12 * (κ ^ 3 * s * q) := by ring
    have h3 : κ ^ 3 * s * q ≤ s * s * q := by
      have := mul_le_mul_of_nonneg_right rs (mul_nonneg hs0 hq0)
      nlinarith
    calc κ * (2 * q * (m + 1) * (l + 1)) = κ * (2 * q * ((m + 1) * (l + 1))) := by ring
      _ ≤ κ * (2 * q * ((2 * κ * s) * (3 * κ))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 12 * (κ ^ 3 * s * q) := h2
      _ ≤ 12 * (s * s * q) := by linarith
      _ = 12 * (q * q) := by rw [rq]
  have S8 : q * q ≤ 64 * (a * (a - 1)) := by
    have h1 : q ≤ 8 * (a - 1) := by linarith
    have h2 : q ≤ 8 * a := by linarith
    nlinarith [mul_le_mul h2 h1 hq0 (by linarith)]
  have key : κ * (q * q + 4 * m * a * l) ≤ (4 * κ + 768) * (a * (a - 1)) := by
    have := mul_le_mul_of_nonneg_left S1 (show (0 : ℝ) ≤ κ by linarith)
    nlinarith [S7, S8]
  have hpos : 0 < κ := by linarith
  have goal' : q * (q * h) - a * (a - 1) * h + m * (2 * h) * 2 * a * l ≤
      (3 + 768 / κ) * (a * (a - 1) * h) := by
    have e : (3 + 768 / κ) * (a * (a - 1) * h) =
        ((4 * κ + 768) * (a * (a - 1))) / κ * h - a * (a - 1) * h := by
      field_simp
      ring
    rw [e]
    have : q * (q * h) + m * (2 * h) * 2 * a * l = (q * q + 4 * m * a * l) * h := by ring
    have hdiv : q * q + 4 * m * a * l ≤ ((4 * κ + 768) * (a * (a - 1))) / κ := by
      rw [le_div_iff₀ hpos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv hh0]
  linarith

theorem fractionalFlowRate_le_sharp (hk : 2 ≤ k) :
    (network p k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 768 / k) / (k + 3)) := by
  unfold Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ENNReal.ofReal_le_ofReal ?_
  have h1 := flow_mul_le hk hf
  have h2 := card_coreEdge_le_sharp (p := p) hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  push_cast at h2
  rw [le_div_iff₀ hk3]
  have h3 : r * (k + 3) * Fintype.card (Demand p k) ≤
      (3 + 768 / k) * Fintype.card (Demand p k) := by
    rw [mul_assoc]
    exact h1.trans h2
  exact le_of_mul_le_mul_right h3 hH

theorem capacity_charZero_le_sharp (hk : 2 ≤ k) (K : Type u) [Field K] [CharZero K] :
    (network p k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 768 / k) / (k + 3)) := by
  unfold Network.linearCodingCapacity
  refine iSup₂_le fun m n => iSup₂_le fun hn h => ?_
  have h1 := mul_card_demand_le hk h
  have h2 := card_coreEdge_le_sharp (p := p) hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1' : ((k : ℝ) + 3) * (Fintype.card (Demand p k) * m) ≤
      ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) * n := by exact_mod_cast h1
  have hreal : (m : ℝ) ≤ (3 + 768 / k) / (k + 3) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk3]
    refine le_of_mul_le_mul_left ?_ hH
    calc (Fintype.card (Demand p k) : ℝ) * (m * (k + 3))
        = ((k : ℝ) + 3) * (Fintype.card (Demand p k) * m) := by ring
      _ ≤ _ := h1'
      _ ≤ (3 + 768 / k) * Fintype.card (Demand p k) * n :=
        mul_le_mul_of_nonneg_right h2 hn'.le
      _ = Fintype.card (Demand p k) * ((3 + 768 / k) * n) := by ring
  refine ENNReal.div_le_of_le_mul ?_
  have hx : (0 : ℝ) ≤ (3 + 768 / k) / (k + 3) := by positivity
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast m]
  exact ENNReal.ofReal_le_ofReal hreal

end

end

theorem cor_separation_sharp : ∀ p : ℕ, p.Prime → ∃ (N : ℕ → Network) (c₁ c₂ : ℝ), 0 < c₁ ∧
    ∀ k, 2 ≤ k →
      (N k).IsSimple ∧ (N k).underlyingGraph.Connected ∧ (∀ e, (N k).cap e = 1) ∧
      (N k).HasLeafTerminals ∧
      c₁ * (k * Real.log k) ≤ Real.log (Fintype.card (N k).V) ∧
      Real.log (Fintype.card (N k).V) ≤ c₂ * (k * Real.log k) ∧
      (∀ (K : Type u) [Field K] [CharP K p],
        (N k).linearCodingCapacity K = 1 ∧ ∃ n, 0 < n ∧ (N k).AchievesRate K n n) ∧
      (∀ (K : Type u) [Field K] [CharZero K],
        (N k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 768 / k) / (k + 3))) ∧
      (N k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 768 / k) / (k + 3)) := by
  intro p hp
  have := Fact.mk hp
  exact ⟨fun k => network p k, 6, 15 + 4 * Real.log p / Real.log 2, by norm_num,
    fun k hk => ⟨network_isSimple hk, network_connected hk, fun _ => rfl,
    network_hasLeafTerminals, log_card_vertex_ge hk, log_card_vertex_le hk,
    fun K _ _ => network_capacity_charP hk K, fun K _ _ => capacity_charZero_le_sharp hk K,
    fractionalFlowRate_le_sharp hk⟩⟩

theorem cor_separation_sharp_tendsto : Tendsto (fun k : ℕ => (768 : ℝ) / k) atTop (𝓝 0) :=
  tendsto_const_div_atTop_nhds_zero_nat 768

theorem cor_separation_sharp_lt_one (k : ℕ) (hk : 1 ≤ k) :
    (3 + 768 / (k : ℝ)) / (k + 3) < 1 ↔ 28 ≤ k := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  rw [div_lt_one (by positivity)]
  constructor
  · intro h
    by_contra hlt
    have hk27 : (k : ℝ) ≤ 27 := by exact_mod_cast (by omega : k ≤ 27)
    have h' : 768 / (k : ℝ) < k := by linarith
    rw [div_lt_iff₀ hkpos] at h'
    nlinarith
  · intro h
    have hk28 : (28 : ℝ) ≤ k := by exact_mod_cast h
    have h' : 768 / (k : ℝ) < k := by
      rw [div_lt_iff₀ hkpos]
      nlinarith
    linarith

end P0017
