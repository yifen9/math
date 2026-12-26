module

public import P0017Scalar.Theorems

public section

universe u

namespace P0017Scalar

open B0073 B0073.Construction

section

open Classical

noncomputable section

variable {p k : ℕ} [Fact p.Prime]

theorem tight_key (κ l l' A M a m : ℝ) (hκ : 0 ≤ κ) (hl : 0 ≤ l) (hll : l ≤ l') (hM0 : 0 ≤ M)
    (hA : a ≤ A) (hM : M ≤ m)
    (hc : 0 ≤ 21 * a - (4 * κ + 21) - 4 * κ * m * (1 + l'))
    (hg : κ * m ^ 2 ≤ a * (21 * a - (4 * κ + 21) - 4 * κ * m * (1 + l'))) :
    4 * κ * A * M + κ * M ^ 2 + 4 * κ * M * A * l + (4 * κ + 21) * A ≤ 21 * A ^ 2 := by
  have hm : 0 ≤ m := hM0.trans hM
  have hl' : 0 ≤ l' := hl.trans hll
  have hP : 0 ≤ 4 * κ * m * (1 + l') := by
    have := mul_nonneg (mul_nonneg hκ hm) (show (0 : ℝ) ≤ 1 + l' by linarith)
    linarith
  have ha : 0 ≤ a := by linarith
  have hA0 : 0 ≤ A := ha.trans hA
  have e1 : κ * A * M ≤ κ * A * m := mul_le_mul_of_nonneg_left hM (mul_nonneg hκ hA0)
  have e2 : κ * (M * M) ≤ κ * (m * m) :=
    mul_le_mul_of_nonneg_left (mul_le_mul hM hM hM0 hm) hκ
  have e3 : κ * A * l * M ≤ κ * A * l' * m :=
    mul_le_mul (mul_le_mul_of_nonneg_left hll (mul_nonneg hκ hA0)) hM hM0
      (mul_nonneg (mul_nonneg hκ hA0) hl')
  have e4 : a * (21 * a - (4 * κ + 21) - 4 * κ * m * (1 + l')) ≤
      A * (21 * a - (4 * κ + 21) - 4 * κ * m * (1 + l')) := mul_le_mul_of_nonneg_right hA hc
  have e5 : 0 ≤ A * (A - a) := mul_nonneg hA0 (by linarith)
  linarith

theorem tight_poly (n t : ℕ) (h : (3 ≤ n ∧ n ^ 3 ≤ t) ∨ (n = 2 ∧ 9 ≤ t)) :
    0 ≤ 21 * (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) - (4 * (n : ℝ) + 21) -
        4 * (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) * (1 + ((n : ℝ) + 5) / 2) ∧
      (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) ^ 2 ≤
        (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) *
        (21 * (((t : ℝ) ^ 2 - 1) / 2 - ((n : ℝ) - 1) * ((t : ℝ) - 1)) - (4 * (n : ℝ) + 21) -
        4 * (n : ℝ) * (2 * ((n : ℝ) - 1) * ((t : ℝ) - 1) + 1) * (1 + ((n : ℝ) + 5) / 2)) := by
  rcases h with ⟨hn, ht⟩ | ⟨rfl, ht⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
    obtain ⟨u, rfl⟩ : ∃ u, t = (j + 3) ^ 3 + u := ⟨t - (j + 3) ^ 3, (Nat.add_sub_of_le ht).symm⟩
    push_cast
    have h1 : 0 ≤
      26 * (j:ℝ) ^ 6 + 372 * (j:ℝ) ^ 5 + 2098 * (j:ℝ) ^ 4 + 68 * (j:ℝ) ^ 3 * (u:ℝ) +
        5836 * (j:ℝ) ^ 3 + 516 * (j:ℝ) ^ 2 * (u:ℝ) + 8170 * (j:ℝ) ^ 2 + 1288 * (j:ℝ) * (u:ℝ) +
        5180 * (j:ℝ) + 42 * (u:ℝ) ^ 2 + 1140 * (u:ℝ) + 876 := by positivity
    have h2 : 0 ≤
      13 * (j:ℝ) ^ 12 + 420 * (j:ℝ) ^ 11 + 6126 * (j:ℝ) ^ 10 + 60 * (j:ℝ) ^ 9 * (u:ℝ) +
        53256 * (j:ℝ) ^ 9 + 1476 * (j:ℝ) ^ 8 * (u:ℝ) + 306699 * (j:ℝ) ^ 8 +
        15932 * (j:ℝ) ^ 7 * (u:ℝ) + 1229288 * (j:ℝ) ^ 7 + 102 * (j:ℝ) ^ 6 * (u:ℝ) ^ 2 +
        99096 * (j:ℝ) ^ 6 * (u:ℝ) + 3503024 * (j:ℝ) ^ 6 + 1692 * (j:ℝ) ^ 5 * (u:ℝ) ^ 2 +
        391836 * (j:ℝ) ^ 5 * (u:ℝ) + 7111360 * (j:ℝ) ^ 5 + 11542 * (j:ℝ) ^ 4 * (u:ℝ) ^ 2 +
        1023288 * (j:ℝ) ^ 4 * (u:ℝ) + 10117239 * (j:ℝ) ^ 4 + 76 * (j:ℝ) ^ 3 * (u:ℝ) ^ 3 +
        41628 * (j:ℝ) ^ 3 * (u:ℝ) ^ 2 + 1769804 * (j:ℝ) ^ 3 * (u:ℝ) + 9684756 * (j:ℝ) ^ 3 +
        636 * (j:ℝ) ^ 2 * (u:ℝ) ^ 3 + 84246 * (j:ℝ) ^ 2 * (u:ℝ) ^ 2 +
        1961848 * (j:ℝ) ^ 2 * (u:ℝ) + 5735210 * (j:ℝ) ^ 2 + 1736 * (j:ℝ) * (u:ℝ) ^ 3 +
        91432 * (j:ℝ) * (u:ℝ) ^ 2 + 1270232 * (j:ℝ) * (u:ℝ) + 1737384 * (j:ℝ) + 21 * (u:ℝ) ^ 4 +
        1620 * (u:ℝ) ^ 3 + 41850 * (u:ℝ) ^ 2 + 367500 * (u:ℝ) + 141012 := by positivity
    constructor <;> linarith
  · obtain ⟨u, rfl⟩ : ∃ u, t = 9 + u := ⟨t - 9, by omega⟩
    push_cast
    have h1 : 0 ≤ 42 * (u:ℝ) ^ 2 + 384 * (u:ℝ) + 124 := by positivity
    have h2 : 0 ≤ 21 * (u:ℝ) ^ 4 + 528 * (u:ℝ) ^ 3 + 4446 * (u:ℝ) ^ 2 + 12736 * (u:ℝ) + 1656 := by
      positivity
    constructor <;> linarith

theorem tight_count (hk : 2 ≤ k) :
    (k : ℝ) * ((fieldOrder p k : ℝ) * fieldOrder p k +
        4 * middleCount p k * earlyCount p k * pathLength k) ≤
      (4 * k + 21) * (earlyCount p k * ((earlyCount p k : ℝ) - 1)) := by
  have hp := (Fact.out : p.Prime).one_lt
  have hAD := earlyCount_add_degreeBound hp hk
  have hs := cube_le_baseOrder (k := k) hp
  have hqe := fieldOrder_eq (p := p) (k := k)
  have hMq : middleCount p k + 2 * earlyCount p k = fieldOrder p k := by
    unfold middleCount lateStart; omega
  have hD1 : 1 ≤ baseOrder p k := by have := eight_le_cube hk; omega
  have rD : (degreeBound p k : ℝ) = ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) := by
    rw [degreeBound, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub hD1, Nat.cast_one]
  have r1 : (fieldOrder p k : ℝ) ≤ 2 * ((earlyCount p k : ℝ) + degreeBound p k) + 1 := by
    exact_mod_cast (by omega : fieldOrder p k ≤ 2 * (earlyCount p k + degreeBound p k) + 1)
  have r2 : (middleCount p k : ℝ) ≤ 2 * (degreeBound p k : ℝ) + 1 := by
    exact_mod_cast middleCount_le hp hk
  have rL : 2 * (pathLength k : ℝ) ≤ k + 5 := by
    exact_mod_cast (by unfold pathLength; omega : 2 * pathLength k ≤ k + 5)
  have rq : (fieldOrder p k : ℝ) = (baseOrder p k : ℝ) * (baseOrder p k : ℝ) := by
    exact_mod_cast hqe
  have rMq : (middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ) = (fieldOrder p k : ℝ) := by
    exact_mod_cast hMq
  rw [← rMq]
  have gen : (3 ≤ k ∧ k ^ 3 ≤ baseOrder p k) ∨ (k = 2 ∧ 9 ≤ baseOrder p k) →
      (k : ℝ) * (((middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ)) *
        ((middleCount p k : ℝ) + 2 * (earlyCount p k : ℝ)) +
        4 * middleCount p k * earlyCount p k * pathLength k) ≤
      (4 * k + 21) * (earlyCount p k * ((earlyCount p k : ℝ) - 1)) := by
    intro h
    obtain ⟨hc, hg⟩ := tight_poly k (baseOrder p k) h
    have hκ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have := tight_key (k : ℝ) (pathLength k : ℝ) (((k : ℝ) + 5) / 2) (earlyCount p k : ℝ)
      (middleCount p k : ℝ)
      (((baseOrder p k : ℝ) ^ 2 - 1) / 2 - ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1))
      (2 * ((k : ℝ) - 1) * ((baseOrder p k : ℝ) - 1) + 1) hκ (Nat.cast_nonneg _)
      (by linarith) (Nat.cast_nonneg _) (by linarith) (by linarith) hc hg
    linarith
  rcases Nat.lt_or_ge k 3 with h3 | h3
  · obtain rfl : k = 2 := by omega
    rcases Nat.lt_or_ge (baseOrder p 2) 9 with h9 | h9
    · have hs8 : baseOrder p 2 = 8 := by norm_num at hs; omega
      have hD7 : degreeBound p 2 = 7 := by simp [degreeBound, hs8]
      have hq : fieldOrder p 2 = 64 := by simp [hqe, hs8]
      have hA : earlyCount p 2 = 25 := by omega
      have hM : middleCount p 2 = 14 := by omega
      have hL : pathLength 2 = 3 := by unfold pathLength; norm_num
      rw [hA, hM, hL]
      norm_num
    · exact gen (Or.inr ⟨rfl, h9⟩)
  · exact gen (Or.inl ⟨h3, hs⟩)

theorem card_coreEdge_le_tight (hk : 2 ≤ k) :
    ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) : ℝ) ≤
      (3 + 21 / k) * Fintype.card (Demand p k) := by
  have hp := (Fact.out : p.Prime).one_lt
  have key := tight_count (p := p) hk
  rw [card_coreBaseEdge hk, card_pathIndex hk, card_demand hk, card_deletedCell hk]
  have h8 := eight_mul_earlyCount hp hk
  have hAD := earlyCount_add_degreeBound hp hk
  have hA1 : 1 ≤ earlyCount p k := by omega
  have hdel : earlyCount p k * (earlyCount p k - 1) * fiberSize p k ≤
      fieldOrder p k * (fieldOrder p k * fiberSize p k) := by
    have : earlyCount p k * (earlyCount p k - 1) ≤ fieldOrder p k * fieldOrder p k :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  push_cast [Nat.cast_sub hdel, Nat.cast_sub hA1]
  have hκ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set q : ℝ := (fieldOrder p k : ℝ)
  set a : ℝ := (earlyCount p k : ℝ)
  set m : ℝ := (middleCount p k : ℝ)
  set l : ℝ := (pathLength k : ℝ)
  set h : ℝ := (fiberSize p k : ℝ)
  set κ : ℝ := (k : ℝ)
  have hh0 : 0 ≤ h := by positivity
  have hpos : 0 < κ := by linarith
  have goal' : q * (q * h) - a * (a - 1) * h + m * (2 * h) * 2 * a * l ≤
      (3 + 21 / κ) * (a * (a - 1) * h) := by
    have e : (3 + 21 / κ) * (a * (a - 1) * h) =
        ((4 * κ + 21) * (a * (a - 1))) / κ * h - a * (a - 1) * h := by
      field_simp
      ring
    rw [e]
    have hdiv : q * q + 4 * m * a * l ≤ ((4 * κ + 21) * (a * (a - 1))) / κ := by
      rw [le_div_iff₀ hpos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hdiv hh0]
  linarith

theorem fractionalFlowRate_le_tight (hk : 2 ≤ k) :
    (network p k).fractionalFlowRate ≤ ENNReal.ofReal ((3 + 21 / k) / (k + 3)) := by
  unfold Network.fractionalFlowRate
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun ⟨f, hf⟩ => ENNReal.ofReal_le_ofReal ?_
  have h1 := flow_mul_le hk hf
  have h2 := card_coreEdge_le_tight (p := p) hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  push_cast at h2
  rw [le_div_iff₀ hk3]
  have h3 : r * (k + 3) * Fintype.card (Demand p k) ≤
      (3 + 21 / k) * Fintype.card (Demand p k) := by
    rw [mul_assoc]
    exact h1.trans h2
  exact le_of_mul_le_mul_right h3 hH

theorem capacity_charZero_le_tight (hk : 2 ≤ k) (K : Type u) [Field K] [CharZero K] :
    (network p k).linearCodingCapacity K ≤ ENNReal.ofReal ((3 + 21 / k) / (k + 3)) := by
  unfold Network.linearCodingCapacity
  refine iSup₂_le fun m n => iSup₂_le fun hn h => ?_
  have h1 := mul_card_demand_le hk h
  have h2 := card_coreEdge_le_tight (p := p) hk
  have hH : (0 : ℝ) < Fintype.card (Demand p k) := by exact_mod_cast card_demand_pos hk
  have hk3 : (0 : ℝ) < k + 3 := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1' : ((k : ℝ) + 3) * (Fintype.card (Demand p k) * m) ≤
      ((Fintype.card (CoreBaseEdge p k) + Fintype.card (PathIndex p k) * pathLength k : ℕ) :
        ℝ) * n := by exact_mod_cast h1
  have hreal : (m : ℝ) ≤ (3 + 21 / k) / (k + 3) * n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk3]
    refine le_of_mul_le_mul_left ?_ hH
    calc (Fintype.card (Demand p k) : ℝ) * (m * (k + 3))
        = ((k : ℝ) + 3) * (Fintype.card (Demand p k) * m) := by ring
      _ ≤ _ := h1'
      _ ≤ (3 + 21 / k) * Fintype.card (Demand p k) * n :=
        mul_le_mul_of_nonneg_right h2 hn'.le
      _ = Fintype.card (Demand p k) * ((3 + 21 / k) * n) := by ring
  refine ENNReal.div_le_of_le_mul ?_
  have hx : (0 : ℝ) ≤ (3 + 21 / k) / (k + 3) := by positivity
  rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_natCast m]
  exact ENNReal.ofReal_le_ofReal hreal

end

end

section

open Classical

theorem cor_scalar_separation_tight (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : 2 ≤ k) :
    (∀ (K : Type u) [Field K] [CharZero K],
      (B0126.Network.scalarNetwork p k).linearCodingCapacity K ≤
        ENNReal.ofReal ((3 + 21 / k) / (k + 3))) ∧
    (B0126.Network.scalarNetwork p k).fractionalFlowRate ≤
      ENNReal.ofReal ((3 + 21 / k) / (k + 3)) :=
  ⟨fun K _ _ => (B0126.Network.le_of_natCast_mul_le B0126.Network.two_mul_exponent_pos
      (B0126.Network.linearCodingCapacity_degreeReduction_splitNetwork_le (fun _ => rfl)
        B0126.Network.two_mul_exponent_pos K)).trans (capacity_charZero_le_tight hk K),
    (B0126.Network.le_of_natCast_mul_le B0126.Network.two_mul_exponent_pos
      (B0126.Network.fractionalFlowRate_degreeReduction_splitNetwork_le (fun _ => rfl)
        B0126.Network.two_mul_exponent_pos)).trans (fractionalFlowRate_le_tight hk)⟩

end

end P0017Scalar
